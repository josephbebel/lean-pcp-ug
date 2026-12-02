import PCP.BGHSV05.EccStar.Program.Descriptor.Systematic
import PCP.BGHSV05.EccStar.Program.FrontierEmit
import PCP.BGHSV05.EccStar.Program.FrontierLivePosition
import PCP.BGHSV05.Machine.Radix.FrontierBudget

/-! Turn joined live positions and a node descriptor into the ECC writer's gate fields. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman EccStarProgramMachine

/-- The opcode, input index, first live argument position, and second live argument position. -/
abbrev ResolvedGate := ℕ × ℕ × ℕ × ℕ

abbrev resolvedGateEncoding := encPair encNat (encPair encNat (encPair encNat encNat))
abbrev gateRecordInputEncoding := encPair encNat (encPair encNat (encPair encNat resolvedGateEncoding))

def descriptorGateFields (p : ResolvedGate) : ℕ × ℕ × ℕ :=
  let (tag, input, a, b) := p
  if tag < 5 then (tag, a, b)
  else if tag < 6 then (1, input, 0)
  else if tag < 7 then (0, 1, 0) else (tag, a, b)

/-- Read a previously computed node from the live vector, or emit its original gate. -/
def descriptorGateRecord (p : ℕ × ℕ × ℕ × ResolvedGate) : LiveProgramRecord :=
  if p.2.1 < p.1 then some (1, p.2.2.1, 0)
  else some (descriptorGateFields p.2.2.2)

theorem computableInPolyTime_descriptorGateFields :
    ComputableInPolyTime descriptorGateFields resolvedGateEncoding
      (encPair encNat (encPair encNat encNat)) := by
  let H := encPair encNat (encPair encNat encNat)
  have ht := ComputableInPolyTime.fst encNat H
  have hr := ComputableInPolyTime.snd encNat H
  have hraw := ht.prod hr.snd'
  have h₅ := ComputableInPolyTime.binary_lt' ht (ComputableInPolyTime.const 5)
  have h₆ := ComputableInPolyTime.binary_lt' ht (ComputableInPolyTime.const 6)
  have h₇ := ComputableInPolyTime.binary_lt' ht (ComputableInPolyTime.const 7)
  have hcopy := (ComputableInPolyTime.const (encOut := encNat) 1).prod
    (hr.fst'.prod (ComputableInPolyTime.const (encOut := encNat) 0))
  have h := h₅.ite hraw (h₆.ite hcopy (h₇.ite (ComputableInPolyTime.const (0, 1, 0)) hraw))
  exact h.of_enc_eq (g := descriptorGateFields) fun p => by
    rcases p with ⟨tag, input, a, b⟩
    simp [descriptorGateFields]

theorem computableInPolyTime_descriptorGateRecord :
    ComputableInPolyTime descriptorGateRecord gateRecordInputEncoding liveProgramRecordEncoding := by
  let H := encPair encNat (encPair encNat resolvedGateEncoding)
  let R := encPair encNat (encPair encNat encNat)
  have hk := ComputableInPolyTime.fst encNat H
  have hr := ComputableInPolyTime.snd encNat H
  have htest := ComputableInPolyTime.binary_lt' hr.fst' hk
  have hcopy := (ComputableInPolyTime.const (encOut := encNat) 1).prod
    (hr.snd'.fst'.prod (ComputableInPolyTime.const (encOut := encNat) 0))
  have hgate := computableInPolyTime_descriptorGateFields.comp hr.snd'.snd'
  have hs : ComputableInDegree (fun p : ℕ × ℕ × ℕ => some p) R
      liveProgramRecordEncoding 1 1 := ComputableInDegree.optionSome
  exact (hs.computableInPolyTime.comp (htest.ite hcopy hgate)).of_enc_eq
    (g := descriptorGateRecord) fun p => by
      by_cases hp : p.2.1 < p.1 <;> simp [descriptorGateRecord, Function.comp_apply, hp]

def resolveGate (pos : ℕ → ℕ) (r : EccNodeDescriptor) : ResolvedGate :=
  (r.1, r.2.1.getD 0, (r.2.2[0]?.map pos).getD 0, (r.2.2[1]?.map pos).getD 0)

theorem descriptorGateRecord_eq (C : SharedBinaryEncoderCircuit inputs outputs) (d k v : ℕ) :
    descriptorGateRecord (k, natDepthRelax C d v, natLivePos C d v,
      resolveGate (natLivePos C d) (circuitNodeDescriptor C v)) =
        liveProgramGateRecord (natSweepGate C d k v) := by
  unfold descriptorGateRecord natSweepGate
  split
  · rfl
  · by_cases hv : v < C.nNodes
    · rw [circuitNodeDescriptor, dite_eq_left hv, dite_eq_left hv]
      unfold circuitNodeDescriptorAt circuitNodeArgumentsAt
      rw [natNodeArgs_val C ⟨v, hv⟩]
      unfold nodeArgList
      generalize C.node ⟨v, hv⟩ = node
      cases node with
      | const b => cases b <;> rfl
      | var _ | wire _ | not _ | and _ _ | xor _ _ => rfl
    · rw [circuitNodeDescriptor, dite_eq_right hv, dite_eq_right hv]
      rfl

/-- One address and its depth and unrelocated gate descriptor. -/
abbrev PendingGate := ℕ × ℕ × EccNodeDescriptor
abbrev pendingGateEncoding := encPair encNat (encPair encNat eccNodeDescriptorEncoding)
abbrev pendingLayerEncoding := encPair encNat (encList pendingGateEncoding)

def pendingGateRequests (layer : ℕ) (g : PendingGate) : List ℕ :=
  if g.2.1 < layer then [g.1] else g.2.2.2.2

theorem computableInPolyTime_pendingGateRequests :
    ComputableInPolyTime (fun p : ℕ × PendingGate => pendingGateRequests p.1 p.2)
      (encPair encNat pendingGateEncoding) (encList encNat) := by
  have hl := ComputableInPolyTime.fst encNat pendingGateEncoding
  have hg := ComputableInPolyTime.snd encNat pendingGateEncoding
  have hs : ComputableInDegree (fun a : ℕ => [a]) encNat (encList encNat) 1 1 :=
    .of_frame fun _ => by simp [encList_cons, encList_nil]
  have h := (ComputableInPolyTime.binary_lt' hg.snd'.fst' hl).ite
    (hs.computableInPolyTime.comp hg.fst') hg.snd'.snd'.snd'.snd'
  exact h.of_enc_eq fun p => by simp [pendingGateRequests, Function.comp_apply]

def pendingLayerRequests (p : ℕ × List PendingGate) : List ℕ :=
  p.2.flatMap (pendingGateRequests p.1)

def pendingLayerWidth (p : ℕ × List PendingGate) : ℕ :=
  (encNat p.1).length + listMax (fun g => (pendingGateEncoding g).length) p.2

theorem computableInTimeAndSpace_pendingLayerRequests :
    ∃ c d : ℕ, ComputableInTimeAndSpace pendingLayerRequests pendingLayerEncoding (encList encNat)
      (fun p => c * ((pendingLayerEncoding p).length +
        (p.2.length + 1) * (pendingLayerWidth p + 1) ^ d + 1))
      (fun p => c * ((pendingLayerWidth p + 1) ^ d + 1)) := by
  exact ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := pendingLayerEncoding) Prod.fst Prod.snd (fun _ => rfl)
    (ComputableInPolyTime.fst encNat pendingGateEncoding) computableInPolyTime_pendingGateRequests
    (g := pendingLayerRequests)
    (fun ⟨layer, gs⟩ => by
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        change encList encNat (pendingGateRequests layer g ++ pendingLayerRequests (layer, gs)) = _
        rw [encList_append, ih]
        rfl)
    (lMax := pendingLayerWidth)
    (fun p j _ => by
      have hs : streamState p.1 (Prod.fst : ℕ × PendingGate → ℕ) p.2 j = p.1 := by
        unfold streamState
        induction p.2.take j with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hs]
      exact Nat.le_add_right _ _)
    (fun _ _ hj => (le_listMax (f := fun g => (pendingGateEncoding g).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))

def pendingGateRecord (layer : ℕ) (g : PendingGate) (positions : List ℕ) : LiveProgramRecord :=
  descriptorGateRecord (layer, g.2.1, positions[0]?.getD 0,
    (g.2.2.1, g.2.2.2.1.getD 0, positions[0]?.getD 0, positions[1]?.getD 0))

theorem pendingGateRecord_map (layer : ℕ) (g : PendingGate) (pos : ℕ → ℕ) :
    pendingGateRecord layer g ((pendingGateRequests layer g).map pos) =
      descriptorGateRecord (layer, g.2.1, pos g.1, resolveGate pos g.2.2) := by
  rcases g with ⟨address, depth, tag, input, args⟩
  by_cases h : depth < layer
  · simp [pendingGateRecord, pendingGateRequests, descriptorGateRecord, h]
  · simp [pendingGateRecord, pendingGateRequests, descriptorGateRecord, resolveGate, h,
      List.getElem?_map]

/-- Consume one contiguous group of returned positions per gate. -/
def pendingLayerRecords (layer : ℕ) : List PendingGate → List ℕ → List LiveProgramRecord
  | [], _ => [none]
  | g :: gs, positions =>
    let n := (pendingGateRequests layer g).length
    pendingGateRecord layer g (positions.take n) ::
      pendingLayerRecords layer gs (positions.drop n)

theorem pendingLayerRecords_map (layer : ℕ) (gs : List PendingGate) (pos : ℕ → ℕ) :
    pendingLayerRecords layer gs ((gs.flatMap (pendingGateRequests layer)).map pos) =
      gs.map (fun g => descriptorGateRecord (layer, g.2.1, pos g.1, resolveGate pos g.2.2)) ++
        [none] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_append, pendingLayerRecords, List.map_cons, List.cons_append]
    rw [← List.length_map (f := pos), List.take_left, List.drop_left, pendingGateRecord_map, ih]

def joinedLayerRecords (width layer : ℕ) (live : List ℕ) (gs : List PendingGate) :
    List LiveProgramRecord :=
  let requests := pendingLayerRequests (layer, gs)
  let positions := positionBatchReplies (width, live, requests)
  pendingLayerRecords layer gs positions

theorem gateRequests_zipIdx_addresses (requests : List α) (start : ℕ) :
    (requests.zipIdx start).map Prod.fst = requests := by
  induction requests generalizing start with
  | nil => rfl
  | cons a tail ih => simp [List.zipIdx_cons, ih]

theorem joinedLayerRecords_eq (width layer : ℕ) (live : List ℕ) (gs : List PendingGate)
    (hn : live.Nodup) (hc : ∀ a ∈ gs.flatMap (pendingGateRequests layer), a ∈ live)
    (hw : ∀ e ∈ (livePositionRequests width live (gs.flatMap (pendingGateRequests layer))).2.map
      Prod.fst, (encNat (depthFetchKey e)).length ≤ width)
    (hi : ∀ i < (gs.flatMap (pendingGateRequests layer)).length, (encNat i).length ≤ width) :
    joinedLayerRecords width layer live gs =
      gs.map (fun g => descriptorGateRecord (layer, g.2.1, live.idxOf g.1,
        resolveGate live.idxOf g.2.2)) ++ [none] := by
  change pendingLayerRecords layer gs
    ((depthRouteReturned (livePositionRequests width live (gs.flatMap (pendingGateRequests layer)))).map
      Prod.snd) = _
  rw [livePositionRequests_returned_eq width live _ hn hc hw hi]
  simp only [List.map_map, Function.comp_def]
  have he := congrArg (List.map live.idxOf)
    (gateRequests_zipIdx_addresses (gs.flatMap (pendingGateRequests layer)) 0)
  simp only [List.map_map, Function.comp_def] at he
  rw [he]
  exact pendingLayerRecords_map layer gs live.idxOf

/-- Request one position per gate in each of two scans. The first scan also
handles copying an earlier gate. The gate address fills unused request slots. -/
def pendingGateLane (second : Bool) (layer : ℕ) (g : PendingGate) : ℕ :=
  if g.2.1 < layer then g.1
  else (g.2.2.2.2[second.toNat]?).getD g.1

theorem computableInPolyTime_pendingGateLane (second : Bool) :
    ComputableInPolyTime (fun p : ℕ × PendingGate => pendingGateLane second p.1 p.2)
      (encPair encNat pendingGateEncoding) encNat := by
  have hl := ComputableInPolyTime.fst encNat pendingGateEncoding
  have hg := ComputableInPolyTime.snd encNat pendingGateEncoding
  have ha := hg.fst'
  have hargs := hg.snd'.snd'.snd'.snd'
  have hi := ComputableInPolyTime.const (encIn := encPair encNat pendingGateEncoding)
    (encOut := encUnary) second.toNat
  have hn := (ComputableInPolyTime.length_list encNat).comp hargs
  have hget := ComputableInPolyTime.listGetDWithInput hargs hi 0
  have h := (ComputableInPolyTime.binary_lt' hg.snd'.fst' hl).ite ha
    ((ComputableInPolyTime.unary_lt' hi hn).ite hget ha)
  refine h.of_enc_eq fun p => ?_
  by_cases hd : p.2.2.1 < p.1
  · simp [pendingGateLane, hd]
  · by_cases hi : second.toNat < p.2.2.2.2.2.length
    · simp [pendingGateLane, hd, hi, List.getD_eq_getElem?_getD]
    · simp [pendingGateLane, hd, hi]

def pendingGateFromLanes (layer : ℕ) (g : PendingGate) (a b : ℕ) : LiveProgramRecord :=
  descriptorGateRecord (layer, g.2.1, a, (g.2.2.1, g.2.2.2.1.getD 0,
    if g.2.2.2.2[0]?.isSome then a else 0, if g.2.2.2.2[1]?.isSome then b else 0))

abbrev pendingGateLaneInputEncoding :=
  encPair encNat (encPair pendingGateEncoding (encPair encNat encNat))

theorem computableInPolyTime_pendingGateFromLanes :
    ComputableInPolyTime (fun p : ℕ × PendingGate × ℕ × ℕ =>
      pendingGateFromLanes p.1 p.2.1 p.2.2.1 p.2.2.2)
      pendingGateLaneInputEncoding liveProgramRecordEncoding := by
  let R := encPair pendingGateEncoding (encPair encNat encNat)
  have hl := ComputableInPolyTime.fst encNat R
  have hr := ComputableInPolyTime.snd encNat R
  have hg := hr.fst'
  have ha := hr.snd'.fst'
  have hb := hr.snd'.snd'
  have hdesc := hg.snd'.snd'
  have hn := (ComputableInPolyTime.length_list encNat).comp hdesc.snd'.snd'
  have hfirst := (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const (encOut := encUnary) 0)
    hn).ite ha (ComputableInPolyTime.const 0)
  have hsecond := (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const (encOut := encUnary) 1)
    hn).ite hb (ComputableInPolyTime.const 0)
  have hinput := (ComputableInPolyTime.optionGetD encNat).comp
    (hdesc.snd'.fst'.prod (ComputableInPolyTime.const 0))
  have h := computableInPolyTime_descriptorGateRecord.comp
    (hl.prod (hg.snd'.fst'.prod (ha.prod (hdesc.fst'.prod (hinput.prod (hfirst.prod hsecond))))))
  exact h.of_enc_eq (encD := liveProgramRecordEncoding)
    (g := fun p : ℕ × PendingGate × ℕ × ℕ => pendingGateFromLanes p.1 p.2.1 p.2.2.1 p.2.2.2)
    fun p => by simp [pendingGateFromLanes, Function.comp_apply]

theorem pendingGateFromLanes_eq (layer : ℕ) (g : PendingGate) (pos : ℕ → ℕ) :
    pendingGateFromLanes layer g (pos (pendingGateLane false layer g))
      (pos (pendingGateLane true layer g)) =
      descriptorGateRecord (layer, g.2.1, pos g.1, resolveGate pos g.2.2) := by
  by_cases h : g.2.1 < layer
  · simp [pendingGateFromLanes, pendingGateLane, descriptorGateRecord, h]
  · cases h₀ : g.2.2.2.2[0]? <;> cases h₁ : g.2.2.2.2[1]? <;>
      simp [pendingGateFromLanes, pendingGateLane, descriptorGateRecord, resolveGate, h, h₀, h₁]

def pendingLayerFromLanes (layer : ℕ) (gs : List PendingGate) (as bs : List ℕ) :
    List LiveProgramRecord :=
  (List.zipWith (fun g (ab : ℕ × ℕ) => pendingGateFromLanes layer g ab.1 ab.2)
    gs (as.zip bs)) ++ [none]

theorem pendingLayerFromLanes_map (layer : ℕ) (gs : List PendingGate) (pos : ℕ → ℕ) :
    pendingLayerFromLanes layer gs
      (gs.map (fun g => pos (pendingGateLane false layer g)))
      (gs.map (fun g => pos (pendingGateLane true layer g))) =
      gs.map (fun g => descriptorGateRecord (layer, g.2.1, pos g.1, resolveGate pos g.2.2)) ++
        [none] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simpa only [pendingLayerFromLanes, List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons,
      List.cons_append, pendingGateFromLanes_eq, List.cons.injEq, true_and] using ih

theorem positionBatchReplies_eq (width : ℕ) (live requests : List ℕ)
    (hn : live.Nodup) (hc : ∀ a ∈ requests, a ∈ live)
    (hw : ∀ e ∈ (livePositionRequests width live requests).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hi : ∀ i < requests.length, (encNat i).length ≤ width) :
    positionBatchReplies (width, live, requests) = requests.map live.idxOf := by
  change (depthRouteReturned (livePositionRequests width live requests)).map Prod.snd = _
  rw [livePositionRequests_returned_eq width live requests hn hc hw hi]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map live.idxOf) (gateRequests_zipIdx_addresses requests 0)

def joinedLayerLaneRecords (width layer : ℕ) (live : List ℕ) (gs : List PendingGate) :
    List LiveProgramRecord :=
  pendingLayerFromLanes layer gs
    (positionBatchReplies (width, live, gs.map (pendingGateLane false layer)))
    (positionBatchReplies (width, live, gs.map (pendingGateLane true layer)))

theorem joinedLayerLaneRecords_eq (width layer : ℕ) (live : List ℕ) (gs : List PendingGate)
    (hn : live.Nodup)
    (hc : ∀ second g, g ∈ gs → pendingGateLane second layer g ∈ live)
    (hw : ∀ second e, e ∈ (livePositionRequests width live (gs.map (pendingGateLane second layer))).2.map
      Prod.fst → (encNat (depthFetchKey e)).length ≤ width)
    (hi : ∀ i < gs.length, (encNat i).length ≤ width) :
    joinedLayerLaneRecords width layer live gs =
      gs.map (fun g => descriptorGateRecord (layer, g.2.1, live.idxOf g.1,
        resolveGate live.idxOf g.2.2)) ++ [none] := by
  have h (second : Bool) :
      positionBatchReplies (width, live, gs.map (pendingGateLane second layer)) =
        gs.map (fun g => live.idxOf (pendingGateLane second layer g)) := by
    have hcover : ∀ a ∈ gs.map (pendingGateLane second layer), a ∈ live := by
      intro a ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      exact hc second g hg
    have hwidth : ∀ i < (gs.map (pendingGateLane second layer)).length,
        (encNat i).length ≤ width := by simpa only [List.length_map] using hi
    simpa only [List.map_map, Function.comp_def] using
      positionBatchReplies_eq width live _ hn hcover (hw second) hwidth
  unfold joinedLayerLaneRecords
  rw [h false, h true]
  exact pendingLayerFromLanes_map layer gs live.idxOf

/-- The gate header is followed by its first and second position replies. -/
abbrev GateReplyRow := Option PendingGate × Bool × ℕ
abbrev GateReplyState := ℕ × PendingGate × ℕ

abbrev gateReplyRowEncoding := encPair (encOption pendingGateEncoding) (encPair encBool encNat)
abbrev gateReplyStateEncoding := encPair encNat (encPair pendingGateEncoding encNat)

def gateReplyNext (p : GateReplyState × GateReplyRow) : GateReplyState :=
  match p.2.1 with
  | some g => (p.1.1, g, 0)
  | none => if p.2.2.1 then p.1 else (p.1.1, p.1.2.1, p.2.2.2)

def gateReplyEmit (p : GateReplyState × GateReplyRow) : List LiveProgramRecord :=
  if p.2.1.isSome then []
  else if p.2.2.1 then [pendingGateFromLanes p.1.1 p.1.2.1 p.1.2.2 p.2.2.2] else []

def gateReplyRows (g : PendingGate) (a b : ℕ) : List GateReplyRow :=
  [(some g, false, 0), (none, false, a), (none, true, b)]

theorem gateReplyRows_stream (s : GateReplyState) (g : PendingGate) (a b : ℕ)
    (rows : List GateReplyRow) :
    streamEmit gateReplyNext (fun p => encList liveProgramRecordEncoding (gateReplyEmit p))
      s (gateReplyRows g a b ++ rows) =
      encList liveProgramRecordEncoding [pendingGateFromLanes s.1 g a b] ++
      streamEmit gateReplyNext (fun p => encList liveProgramRecordEncoding (gateReplyEmit p))
        (s.1, g, a) rows := by
  rfl

theorem computableInPolyTime_gateReplyNext :
    ComputableInPolyTime gateReplyNext (encPair gateReplyStateEncoding gateReplyRowEncoding)
      gateReplyStateEncoding := by
  have hs := ComputableInPolyTime.fst gateReplyStateEncoding gateReplyRowEncoding
  have hr := ComputableInPolyTime.snd gateReplyStateEncoding gateReplyRowEncoding
  have hg := (ComputableInPolyTime.optionGetD pendingGateEncoding).comp
    (hr.fst'.prod (ComputableInPolyTime.const (0, 0, 0, none, [])))
  have hheader := hs.fst'.prod (hg.prod (ComputableInPolyTime.const (encOut := encNat) 0))
  have hfirst := hs.fst'.prod (hs.snd'.fst'.prod hr.snd'.snd')
  exact (hr.fst'.optionIsSome.ite hheader (hr.snd'.fst'.ite hs hfirst)).of_enc_eq
    (g := gateReplyNext) fun ⟨s, g, b, n⟩ => by
      cases g <;> cases b <;> rfl

theorem computableInPolyTime_gateReplyEmit :
    ComputableInPolyTime gateReplyEmit (encPair gateReplyStateEncoding gateReplyRowEncoding)
      (encList liveProgramRecordEncoding) := by
  let E := encPair gateReplyStateEncoding gateReplyRowEncoding
  have hs := ComputableInPolyTime.fst gateReplyStateEncoding gateReplyRowEncoding
  have hr := ComputableInPolyTime.snd gateReplyStateEncoding gateReplyRowEncoding
  have harg := hs.fst'.prod (hs.snd'.fst'.prod (hs.snd'.snd'.prod hr.snd'.snd'))
  have hsingle : ComputableInDegree (fun a : LiveProgramRecord => [a]) liveProgramRecordEncoding
      (encList liveProgramRecordEncoding) 1 1 := .of_frame fun _ => by simp [encList_cons, encList_nil]
  have hout := hsingle.computableInPolyTime.comp (computableInPolyTime_pendingGateFromLanes.comp harg)
  have hn := ComputableInPolyTime.const (encIn := E) (encOut := encList liveProgramRecordEncoding) []
  exact (hr.fst'.optionIsSome.ite hn (hr.snd'.fst'.ite hout hn)).of_enc_eq
    (g := gateReplyEmit) fun ⟨s, g, b, n⟩ => by
      cases g <;> cases b <;> rfl

abbrev gateReplyScanEncoding := encPair gateReplyStateEncoding (encList gateReplyRowEncoding)

def gateReplyScan (p : GateReplyState × List GateReplyRow) : List LiveProgramRecord :=
  (List.scanl (fun s r => gateReplyNext (s, r)) p.1 p.2).zip p.2 |>.flatMap gateReplyEmit

theorem gateReplyScan_cons (s : GateReplyState) (r : GateReplyRow) (rs : List GateReplyRow) :
    gateReplyScan (s, r :: rs) = gateReplyEmit (s, r) ++ gateReplyScan (gateReplyNext (s, r), rs) := by
  simp [gateReplyScan, List.scanl_cons]

theorem gateReplyScan_stream (s : GateReplyState) (rs : List GateReplyRow) :
    encList liveProgramRecordEncoding (gateReplyScan (s, rs)) =
      streamEmit gateReplyNext (fun p => encList liveProgramRecordEncoding (gateReplyEmit p)) s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [gateReplyScan_cons, encList_append, ih]; rfl

theorem gateReplyScan_groups (s : GateReplyState) (gs : List (PendingGate × ℕ × ℕ)) :
    gateReplyScan (s, gs.flatMap (fun g => gateReplyRows g.1 g.2.1 g.2.2)) =
      gs.map (fun g => pendingGateFromLanes s.1 g.1 g.2.1 g.2.2) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, gateReplyRows, List.cons_append, List.nil_append,
      gateReplyScan_cons, List.map_cons]
    change pendingGateFromLanes s.1 g.1 g.2.1 g.2.2 ::
      gateReplyScan ((s.1, g.1, g.2.1), gs.flatMap (fun g => gateReplyRows g.1 g.2.1 g.2.2)) = _
    rw [ih]

def gateReplyMaxWidth (rows : List GateReplyRow) : ℕ :=
  listMax (fun r => (gateReplyRowEncoding r).length) rows

def gateReplyScanWidth (p : GateReplyState × List GateReplyRow) : ℕ :=
  (gateReplyStateEncoding p.1).length + 3 * gateReplyMaxWidth p.2

theorem gateReplyState_bounds (s : GateReplyState) (rows : List GateReplyRow)
    (j : ℕ) (hj : j ≤ rows.length) :
    let state := streamState s gateReplyNext rows j
    state.1 = s.1 ∧
      (pendingGateEncoding state.2.1).length ≤
        (pendingGateEncoding s.2.1).length + gateReplyMaxWidth rows ∧
      (encNat state.2.2).length ≤ (encNat s.2.2).length + gateReplyMaxWidth rows := by
  induction j with
  | zero => exact ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | succ j ih =>
    have hj' : j < rows.length := hj
    have hm : (gateReplyRowEncoding rows[j]).length ≤ gateReplyMaxWidth rows :=
      le_listMax (f := fun r => (gateReplyRowEncoding r).length) (List.getElem_mem hj')
    rw [streamState_succ _ _ _ hj']
    obtain ⟨hl, hg, hn⟩ := ih (Nat.le_of_succ_le hj)
    rcases he : rows[j] with ⟨g, b, n⟩
    rw [he] at hm
    cases g with
    | none =>
      cases b
      · refine ⟨hl, hg, ?_⟩
        simp only [gateReplyRowEncoding, length_encPair] at hm
        change (encNat n).length ≤ _
        omega
      · exact ⟨hl, hg, hn⟩
    | some g =>
      refine ⟨hl, ?_, ?_⟩
      · simp only [gateReplyRowEncoding, length_encPair, encOption_some, List.length_cons] at hm
        change (pendingGateEncoding g).length ≤ _
        simp only [pendingGateEncoding, eccNodeDescriptorEncoding, eccNodeArgumentsEncoding,
          length_encPair]
        omega
      · exact (length_encNat_mono (Nat.zero_le _)).trans (Nat.le_add_right _ _)

theorem computableInTimeAndSpace_gateReplyScan :
    ∃ c d : ℕ, ComputableInTimeAndSpace gateReplyScan gateReplyScanEncoding
      (encList liveProgramRecordEncoding)
      (fun p => c * ((gateReplyScanEncoding p).length +
        (p.2.length + 1) * (gateReplyScanWidth p + 1) ^ d + 1))
      (fun p => c * ((gateReplyScanWidth p + 1) ^ d + 1)) := by
  apply ComputableInTimeAndSpace.streamFold_pair_list (encIn := gateReplyScanEncoding)
    Prod.fst Prod.snd (fun _ => rfl) computableInPolyTime_gateReplyNext computableInPolyTime_gateReplyEmit
    (g := gateReplyScan) (fun p => gateReplyScan_stream p.1 p.2) (lMax := gateReplyScanWidth)
  · intro p j hj
    obtain ⟨hl, hg, hn⟩ := gateReplyState_bounds p.1 p.2 j hj
    simp only [gateReplyScanWidth, gateReplyStateEncoding, length_encPair, hl]
    simp only [pendingGateEncoding, eccNodeDescriptorEncoding, eccNodeArgumentsEncoding,
      length_encPair] at hg
    omega
  · intro p j hj
    have hm : (gateReplyRowEncoding p.2[j]).length ≤ gateReplyMaxWidth p.2 :=
      le_listMax (f := fun r => (gateReplyRowEncoding r).length) (List.getElem_mem hj)
    unfold gateReplyScanWidth
    omega

def gateReplyScanBudget (d : ℕ) (p : GateReplyState × List GateReplyRow) : ℕ :=
  (gateReplyScanEncoding p).length + (p.2.length + 1) * (gateReplyScanWidth p + 1) ^ d + 1

theorem computableInO_gateReplyScan :
    ∃ d : ℕ, ComputableInO gateReplyScan gateReplyScanEncoding (encList liveProgramRecordEncoding)
      (gateReplyScanBudget d) (gateReplyScanBudget d) := by
  obtain ⟨c, d, hs⟩ := computableInTimeAndSpace_gateReplyScan
  refine ⟨d, ComputableInO.of_bounds hs c
    (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)) ?_ ?_⟩
  · intro p
    apply Nat.mul_le_mul_left
    have hm := Nat.le_mul_of_pos_left ((gateReplyScanWidth p + 1) ^ d) (Nat.succ_pos p.2.length)
    simp only [Nat.succ_eq_add_one] at hm
    unfold gateReplyScanBudget
    omega
  · exact fun p => (hs.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

def gateReplyHeader (g : PendingGate × ℕ) : ℕ × GateReplyRow :=
  (3 * g.2, some g.1, false, 0)

def gateReplyRequests (layer : ℕ) (g : PendingGate × ℕ) : List DepthRouteEntry :=
  [depthRoundRequest (3 * g.2 + 1, pendingGateLane false layer g.1),
    depthRoundRequest (3 * g.2 + 2, pendingGateLane true layer g.1)]

def gateReplyValue (r : ℕ × ℕ) : ℕ × GateReplyRow :=
  (r.1, none, r.1 % 3 = 2, r.2)

theorem gateReplyValue_first (i a : ℕ) :
    gateReplyValue (3 * i + 1, a) = (3 * i + 1, none, false, a) := by
  simp [gateReplyValue]

theorem gateReplyValue_second (i b : ℕ) :
    gateReplyValue (3 * i + 2, b) = (3 * i + 2, none, true, b) := by
  simp [gateReplyValue]

abbrev keyedGateReplyEncoding := encPair encNat gateReplyRowEncoding

def keyedGateReplyRadix (r : ℕ × GateReplyRow) : RadixRecord (ℕ × GateReplyRow) :=
  (encNat r.1, r)

def gateReplyRadixInput (p : ℕ × List (ℕ × GateReplyRow)) :
    ℕ × List (RadixRecord (ℕ × GateReplyRow)) :=
  (p.1, p.2.map keyedGateReplyRadix)

def sortKeyedGateReplyRows (p : ℕ × List (ℕ × GateReplyRow)) : List (ℕ × GateReplyRow) :=
  (frontierRadixSort (gateReplyRadixInput p)).map Prod.snd

def sortGateReplyRows (p : ℕ × List (ℕ × GateReplyRow)) : List GateReplyRow :=
  (sortKeyedGateReplyRows p).map Prod.snd

abbrev gateReplySortEncoding := encPair encNat (encList keyedGateReplyEncoding)

theorem computableInO_gateReplyRadixInput :
    ComputableInO gateReplyRadixInput gateReplySortEncoding
      (frontierRadixInputEncoding keyedGateReplyEncoding)
      (fun p => (gateReplySortEncoding p).length) (fun p => (gateReplySortEncoding p).length) := by
  let E := keyedGateReplyEncoding
  let L := encList E
  have hbits : ComputableInDegree (fun n => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have htag : ComputableInO keyedGateReplyRadix E (frontierRadixRecordEncoding E)
      (fun p => (E p).length) (fun p => (E p).length) := by
    have h := (hbits.inO_one.comp_linear (ComputableInO.fst encNat gateReplyRowEncoding)).prod
      (ComputableInO.id' (encMid := E))
    exact h.mono 2 (fun _ => by simp only [E, keyedGateReplyEncoding]; omega)
      (fun _ => by simp only [E, keyedGateReplyEncoding]; omega)
  have h := (ComputableInO.fst encNat L).prod
    ((computableInO_mapRecords_linear htag).comp_linear (ComputableInO.snd encNat L))
  exact h.mono 2 (fun _ => by simp only [gateReplySortEncoding, E, L]; omega)
    (fun _ => by simp only [gateReplySortEncoding, E, L]; omega)

def gateReplySortBudget (d : ℕ) (p : ℕ × List (ℕ × GateReplyRow)) : ℕ :=
  (gateReplySortEncoding p).length +
    frontierRadixSortBudget keyedGateReplyEncoding d (gateReplyRadixInput p)

theorem computableInO_sortGateReplyRows :
    ∃ d : ℕ, ComputableInO sortGateReplyRows gateReplySortEncoding (encList gateReplyRowEncoding)
      (gateReplySortBudget d) (gateReplySortBudget d) := by
  obtain ⟨d, hs⟩ := computableInO_frontierRadixSort keyedGateReplyEncoding
  have hproj := computableInO_mapRecords_linear (ComputableInO.snd encBits keyedGateReplyEncoding)
  have hpayload := computableInO_mapRecords_linear (ComputableInO.snd encNat gateReplyRowEncoding)
  exact ⟨d, (hpayload.comp_linear (hproj.comp_linear hs)).comp' computableInO_gateReplyRadixInput⟩

abbrev gateReplyRenderEncoding := encPair encNat gateReplySortEncoding

def gateReplySortedScanInput (p : ℕ × (ℕ × List (ℕ × GateReplyRow))) :
    GateReplyState × List GateReplyRow :=
  ((p.1, (0, 0, 0, none, []), 0), sortGateReplyRows p.2)

def gateReplyRender (p : ℕ × (ℕ × List (ℕ × GateReplyRow))) : List LiveProgramRecord :=
  gateReplyScan (gateReplySortedScanInput p) ++ [none]

def gateReplyRenderBudget (a b : ℕ) (p : ℕ × (ℕ × List (ℕ × GateReplyRow))) : ℕ :=
  (gateReplyRenderEncoding p).length + gateReplySortBudget a p.2 +
    gateReplyScanBudget b (gateReplySortedScanInput p)

theorem computableInO_gateReplyRender :
    ∃ a b : ℕ, ComputableInO gateReplyRender gateReplyRenderEncoding
      (encList liveProgramRecordEncoding) (gateReplyRenderBudget a b) (gateReplyRenderBudget a b) := by
  obtain ⟨a, hsort⟩ := computableInO_sortGateReplyRows
  obtain ⟨b, hscan⟩ := computableInO_gateReplyScan
  let L := encList liveProgramRecordEncoding
  have hl := ComputableInO.fst encNat gateReplySortEncoding
  have hr := ComputableInO.snd encNat gateReplySortEncoding
  have hc := ComputableInO.const (encIn := gateReplyRenderEncoding)
    (encMid := encPair pendingGateEncoding encNat) ((0, 0, 0, none, []), 0)
  have hp := (hl.prod hc).prod (hsort.comp' hr)
  have he : ComputableInO (fun rs : List LiveProgramRecord => rs ++ [none]) L L
      (fun rs => (L rs).length) (fun rs => (L rs).length) := by
    have h := (ComputableInO.id' (encMid := L)).listAppend'
      (ComputableInO.const (encIn := L) (encMid := L) [none])
    exact h.mono 2 (fun _ => by omega) (fun _ => by omega)
  refine ⟨a, b, (he.comp_linear (hscan.comp' hp)).mono 3 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [gateReplyRenderBudget, gateReplySortedScanInput, gateReplyRenderEncoding]; omega

theorem sortKeyedGateReplyRows_perm (p : ℕ × List (ℕ × GateReplyRow)) :
    (sortKeyedGateReplyRows p).Perm p.2 := by
  have h := (frontierRadixStep_perm (0, p.2.map keyedGateReplyRadix) p.1).map
    (Prod.snd : RadixRecord (ℕ × GateReplyRow) → ℕ × GateReplyRow)
  simpa [sortKeyedGateReplyRows, gateReplyRadixInput, keyedGateReplyRadix, frontierRadixSort,
    List.map_map, Function.comp_def] using h

theorem sortKeyedGateReplyRows_keys (p : ℕ × List (ℕ × GateReplyRow)) :
    (sortKeyedGateReplyRows p).map Prod.fst = radixLiveAddresses (p.1, p.2.map Prod.fst) := by
  unfold sortKeyedGateReplyRows gateReplyRadixInput radixLiveAddresses radixLiveInput
  rw [frontierRadixSort_stable, frontierRadixSort_stable, List.map_flatMap, List.map_flatMap,
    List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  induction p.2 with
  | nil => rfl
  | cons e tail ih =>
    by_cases h : frontierRadixKey (encNat e.1) p.1 = j <;>
      simp only [List.map_cons, List.filter_cons, keyedGateReplyRadix,
        radixLiveAddress, beq_iff_eq, h, ite_true, ite_false, ih]

theorem sortGateReplyRows_eq (width : ℕ) (rows expected : List (ℕ × GateReplyRow))
    (hp : rows.Perm expected)
    (hw : ∀ e ∈ rows, (encNat e.1).length ≤ width)
    (hs : expected.Pairwise (fun a b => a.1 < b.1)) :
    sortGateReplyRows (width, rows) = expected.map Prod.snd := by
  have he : (sortKeyedGateReplyRows (width, rows)).Perm expected :=
    (sortKeyedGateReplyRows_perm _).trans hp
  have ho : (sortKeyedGateReplyRows (width, rows)).Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [← List.pairwise_map, sortKeyedGateReplyRows_keys]
    apply radixLiveAddresses_sorted
    intro n hn
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
    exact hw e he
  have hn : (expected.map Prod.fst).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact hs.imp fun h => Nat.ne_of_lt h
  have hkeys := (he.map Prod.fst).nodup_iff.mpr hn
  have ht : (sortKeyedGateReplyRows (width, rows)).Pairwise (fun a b => a.1 < b.1) := by
    unfold List.Nodup at hkeys
    rw [List.pairwise_map] at hkeys
    exact (ho.and hkeys).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  unfold sortGateReplyRows
  exact congrArg (List.map Prod.snd) (List.Perm.eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim) ht hs he)

theorem computableInPolyTime_gateReplyHeader :
    ComputableInPolyTime gateReplyHeader (encPair pendingGateEncoding encNat)
      keyedGateReplyEncoding := by
  let E := encPair pendingGateEncoding encNat
  have hg := ComputableInPolyTime.fst pendingGateEncoding encNat
  have hi := ComputableInPolyTime.snd pendingGateEncoding encNat
  have hk := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.const (encOut := encNat) 3).prod hi)
  have hs : ComputableInDegree (fun g : PendingGate => some g) pendingGateEncoding
      (encOption pendingGateEncoding) 1 1 := ComputableInDegree.optionSome
  have ht := ComputableInPolyTime.const (encIn := E) (encOut := encPair encBool encNat) (false, 0)
  exact hk.prod ((hs.computableInPolyTime.comp hg).prod ht)

theorem computableInPolyTime_gateReplyValue :
    ComputableInPolyTime gateReplyValue depthRouteResultEncoding keyedGateReplyEncoding := by
  let E := depthRouteResultEncoding
  have hk := ComputableInPolyTime.fst encNat encNat
  have hv := ComputableInPolyTime.snd encNat encNat
  have hm := ComputableInPolyTime.binary_mod' hk (ComputableInPolyTime.const 3)
  have hb := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) hm
  have hn := ComputableInPolyTime.const (encIn := E) (encOut := encOption pendingGateEncoding) none
  exact (hk.prod (hn.prod (hb.prod hv))).of_enc_eq (g := gateReplyValue) fun p => by
    have h : 1 < p.1 % 3 ↔ p.1 % 3 = 2 := by omega
    simp [gateReplyValue, h]

abbrev gateReplyRequestInputEncoding := encPair encNat (encPair pendingGateEncoding encNat)

theorem computableInPolyTime_gateReplyRequest (second : Bool) (slot : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × PendingGate × ℕ =>
        depthRoundRequest (3 * p.2.2 + slot, pendingGateLane second p.1 p.2.1))
      gateReplyRequestInputEncoding depthRouteEntryEncoding := by
  let H := encPair pendingGateEncoding encNat
  let E := encPair encNat H
  have hl := ComputableInPolyTime.fst encNat H
  have hr := ComputableInPolyTime.snd encNat H
  have hi : ComputableInPolyTime (fun p : ℕ × PendingGate × ℕ => 3 * p.2.2) E encNat :=
    ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.const (encOut := encNat) 3).prod hr.snd')
  have hg := hl.prod hr.fst'
  exact computableInPolyTime_depthRoundRequest.comp
    ((ComputableInPolyTime.binary_add' hi (ComputableInPolyTime.const slot)).prod
      ((computableInPolyTime_pendingGateLane second).comp hg))

theorem computableInPolyTime_gateReplyRequests :
    ComputableInPolyTime (fun p : ℕ × PendingGate × ℕ => gateReplyRequests p.1 p.2)
      gateReplyRequestInputEncoding (encList depthRouteEntryEncoding) := by
  have h₁ := computableInPolyTime_gateReplyRequest false 1
  have h₂ := computableInPolyTime_gateReplyRequest true 2
  have he := ComputableInPolyTime.const (encIn := gateReplyRequestInputEncoding)
    (encOut := encList depthRouteEntryEncoding) []
  have hc := ComputableInPolyTime.cons depthRouteEntryEncoding
  apply ComputableInPolyTime.of_enc_eq (hc.comp (h₁.prod (hc.comp (h₂.prod he))))
  intro p
  rfl

def gateReplyGroup (i : ℕ) (g : PendingGate) (a b : ℕ) : List (ℕ × GateReplyRow) :=
  [gateReplyHeader (g, i), gateReplyValue (3 * i + 1, a), gateReplyValue (3 * i + 2, b)]

theorem gateReplyGroup_rows (i : ℕ) (g : PendingGate) (a b : ℕ) :
    (gateReplyGroup i g a b).map Prod.snd = gateReplyRows g a b := by
  simp [gateReplyGroup, gateReplyRows, gateReplyHeader, gateReplyValue_first, gateReplyValue_second]

def renderGateReplies (width layer : ℕ) (gs : List (PendingGate × ℕ))
    (replies : List (ℕ × ℕ)) : List LiveProgramRecord :=
  gateReplyRender (layer, width, gs.map gateReplyHeader ++ replies.map gateReplyValue)

theorem renderGateReplies_eq (width layer : ℕ) (gs : List (PendingGate × ℕ))
    (replies : List (ℕ × ℕ)) (expected : List ((PendingGate × ℕ) × ℕ × ℕ))
    (hp : (gs.map gateReplyHeader ++ replies.map gateReplyValue).Perm
      (expected.flatMap fun e => gateReplyGroup e.1.2 e.1.1 e.2.1 e.2.2))
    (hw : ∀ e ∈ gs.map gateReplyHeader ++ replies.map gateReplyValue,
      (encNat e.1).length ≤ width)
    (hs : (expected.flatMap fun e => gateReplyGroup e.1.2 e.1.1 e.2.1 e.2.2).Pairwise
      (fun a b => a.1 < b.1)) :
    renderGateReplies width layer gs replies =
      expected.map (fun e => pendingGateFromLanes layer e.1.1 e.2.1 e.2.2) ++ [none] := by
  simp only [renderGateReplies, gateReplyRender, gateReplySortedScanInput]
  rw [sortGateReplyRows_eq _ _ _ hp hw hs]
  simp only [List.map_flatMap, gateReplyGroup_rows]
  have h := gateReplyScan_groups (layer, (0, 0, 0, none, []), 0)
    (expected.map fun e => (e.1.1, e.2.1, e.2.2))
  simp only [List.flatMap_map, List.map_map, Function.comp_def] at h
  rw [h]

def gateReplyExpected (layer : ℕ) (pos : ℕ → ℕ) (g : PendingGate × ℕ) :
    (PendingGate × ℕ) × ℕ × ℕ :=
  (g, pos (pendingGateLane false layer g.1), pos (pendingGateLane true layer g.1))

def gateReplyExpectedPair (layer : ℕ) (pos : ℕ → ℕ) (g : PendingGate × ℕ) :
    List (ℕ × ℕ) :=
  [(3 * g.2 + 1, pos (pendingGateLane false layer g.1)),
    (3 * g.2 + 2, pos (pendingGateLane true layer g.1))]

theorem gateReplyHeaders_append_perm (layer : ℕ) (pos : ℕ → ℕ) (gs : List (PendingGate × ℕ)) :
    (gs.map gateReplyHeader ++ (gs.flatMap (gateReplyExpectedPair layer pos)).map gateReplyValue).Perm
      (gs.flatMap fun e => gateReplyGroup e.2 e.1
        (pos (pendingGateLane false layer e.1)) (pos (pendingGateLane true layer e.1))) := by
  induction gs with
  | nil => exact List.Perm.nil
  | cons g gs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.cons_append]
    apply List.Perm.cons
    rw [← List.append_assoc]
    exact ((List.perm_append_comm (l₁ := gs.map gateReplyHeader)
      (l₂ := (gateReplyExpectedPair layer pos g).map gateReplyValue)).append_right _).trans
      (by
        rw [List.append_assoc]
        exact ih.append_left _)

theorem gateReplyGroups_order (layer : ℕ) (pos : ℕ → ℕ) (gs : List (PendingGate × ℕ))
    (hs : gs.Pairwise (fun a b => a.2 < b.2)) :
    (gs.flatMap fun e => gateReplyGroup e.2 e.1
      (pos (pendingGateLane false layer e.1)) (pos (pendingGateLane true layer e.1))).Pairwise
      (fun a b => a.1 < b.1) := by
  induction gs with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih htail, ?_⟩
    · simp [gateReplyGroup, gateReplyHeader, gateReplyValue]
    · intro a ha b hb
      obtain ⟨e, he, hb⟩ := List.mem_flatMap.mp hb
      have h := hhead e he
      simp only [gateReplyGroup, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp only [gateReplyHeader, gateReplyValue] <;> omega

def produceGateReplyRows (width layer : ℕ) (live : List ℕ) (gs : List (PendingGate × ℕ)) :
    List LiveProgramRecord :=
  let requests := gs.flatMap (gateReplyRequests layer)
  let entries := (live.zipIdx 0).map depthRoundStored ++ requests
  let replies := (depthRouteReturnedInput (width, entries)).2
  renderGateReplies width layer gs replies

theorem gateReplyRequest_filterMap (layer : ℕ) (pos : ℕ → ℕ) (gs : List (PendingGate × ℕ)) :
    (gs.flatMap (gateReplyRequests layer)).filterMap
      (fun e => if e.1.2.isSome then none else some (e.2, pos e.1.1)) =
      gs.flatMap (gateReplyExpectedPair layer pos) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [List.flatMap_cons, gateReplyRequests,
      gateReplyExpectedPair, depthRoundRequest, ih]

theorem produceGateReplyRows_replies (width layer : ℕ) (live : List ℕ)
    (gs : List (PendingGate × ℕ)) (hn : live.Nodup)
    (hc : ∀ second g, g ∈ gs → pendingGateLane second layer g.1 ∈ live)
    (hw : ∀ e ∈ ((live.zipIdx 0).map depthRoundStored ++
      gs.flatMap (gateReplyRequests layer)).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width) :
    (depthRouteReturnedInput (width, (live.zipIdx 0).map depthRoundStored ++
      gs.flatMap (gateReplyRequests layer))).2.Perm
      (gs.flatMap (gateReplyExpectedPair layer live.idxOf)) := by
  let req := gs.flatMap (gateReplyRequests layer)
  let stored := (live.zipIdx 0).map depthRoundStored
  have hs : stored.map Prod.fst = live.map (fun a => (a, some (live.idxOf a))) := by
    simp [stored, livePosition_zipIdx_eq_map live hn, List.map_map, Function.comp_def,
      depthRoundStored]
  have hr : ∀ e ∈ req, e.1.2 = none ∧ e.1.1 ∈ live := by
    intro e he
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp he
    simp only [gateReplyRequests, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, hc false g hg⟩
    · exact ⟨rfl, hc true g hg⟩
  have hval : ∀ a d, (a, some d) ∈ (stored ++ req).map Prod.fst → d = live.idxOf a := by
    intro a d h
    rw [List.map_append, hs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, _, hx⟩ := List.mem_map.mp h
      cases hx
      rfl
    · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
      have ht := (hr e he).1
      rw [hEq] at ht
      cases ht
  have hcover : ∀ a, (a, none) ∈ (stored ++ req).map Prod.fst →
      (a, some (live.idxOf a)) ∈ (stored ++ req).map Prod.fst := by
    intro a h
    rw [List.map_append, hs, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨x, _, hx⟩ := List.mem_map.mp h
      cases hx
    · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
      have ht := (hr e he).2
      rw [hEq] at ht
      exact Or.inl (List.mem_map.mpr ⟨a, ht, rfl⟩)
  have h := depthRouteReturnedInput_perm live.idxOf (width, stored ++ req) hw hval hcover
  rw [← gateReplyRequest_filterMap layer live.idxOf gs]
  simpa [stored, req, List.filterMap_append, List.filterMap_map, Function.comp_def,
    depthRoundStored] using h

theorem produceGateReplyRows_eq (width layer : ℕ) (live : List ℕ)
    (gs : List (PendingGate × ℕ)) (hn : live.Nodup)
    (hc : ∀ second g, g ∈ gs → pendingGateLane second layer g.1 ∈ live)
    (hw : ∀ e ∈ ((live.zipIdx 0).map depthRoundStored ++
      gs.flatMap (gateReplyRequests layer)).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hi : gs.Pairwise (fun a b => a.2 < b.2))
    (hk : ∀ g ∈ gs, (encNat (3 * g.2 + 2)).length ≤ width) :
    produceGateReplyRows width layer live gs =
      gs.map (fun g => descriptorGateRecord (layer, g.1.2.1, live.idxOf g.1.1,
        resolveGate live.idxOf g.1.2.2)) ++ [none] := by
  let replies := (depthRouteReturnedInput (width, (live.zipIdx 0).map depthRoundStored ++
    gs.flatMap (gateReplyRequests layer))).2
  have hp := produceGateReplyRows_replies width layer live gs hn hc hw
  let expected := gs.map (gateReplyExpected layer live.idxOf)
  have hperm : (gs.map gateReplyHeader ++ replies.map gateReplyValue).Perm
      (expected.flatMap fun e => gateReplyGroup e.1.2 e.1.1 e.2.1 e.2.2) := by
    rw [List.flatMap_map]
    exact ((hp.map gateReplyValue).append_left _).trans (gateReplyHeaders_append_perm layer live.idxOf gs)
  change renderGateReplies width layer gs replies = _
  rw [renderGateReplies_eq width layer gs replies expected hperm]
  · simp only [expected, List.map_map, Function.comp_def, gateReplyExpected]
    congr 1
    apply List.map_congr_left
    intro g _
    exact pendingGateFromLanes_eq layer g.1 live.idxOf
  · intro e he
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp (hperm.mem_iff.mp he)
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
    simp only [gateReplyExpected, gateReplyGroup, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact (length_encNat_mono (by
      simp only [gateReplyHeader, gateReplyValue]
      omega)).trans (hk g hg')
  · simpa only [expected, List.flatMap_map, Function.comp_def, gateReplyExpected] using
      gateReplyGroups_order layer live.idxOf gs hi

abbrev indexedPendingGateEncoding := encPair pendingGateEncoding encNat
abbrev gateRequestStreamEncoding := encPair encNat (encList indexedPendingGateEncoding)

def gateRequestStream (p : ℕ × List (PendingGate × ℕ)) : List DepthRouteEntry :=
  p.2.flatMap (gateReplyRequests p.1)

def gateRequestStreamWidth (p : ℕ × List (PendingGate × ℕ)) : ℕ :=
  (encNat p.1).length + listMax (fun g => (indexedPendingGateEncoding g).length) p.2

theorem computableInTimeAndSpace_gateRequestStream :
    ∃ c d : ℕ, ComputableInTimeAndSpace gateRequestStream gateRequestStreamEncoding
      (encList depthRouteEntryEncoding)
      (fun p => c * ((gateRequestStreamEncoding p).length +
        (p.2.length + 1) * (gateRequestStreamWidth p + 1) ^ d + 1))
      (fun p => c * ((gateRequestStreamWidth p + 1) ^ d + 1)) := by
  exact ComputableInTimeAndSpace.streamFold_pair_list (encIn := gateRequestStreamEncoding)
    Prod.fst Prod.snd (fun _ => rfl) (ComputableInPolyTime.fst encNat indexedPendingGateEncoding)
    computableInPolyTime_gateReplyRequests (g := gateRequestStream)
    (fun ⟨layer, gs⟩ => by
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        change encList depthRouteEntryEncoding (gateReplyRequests layer g ++
          gateRequestStream (layer, gs)) = _
        rw [encList_append, ih]
        rfl)
    (lMax := gateRequestStreamWidth)
    (fun p j _ => by
      have hs : streamState p.1 (Prod.fst : ℕ × (PendingGate × ℕ) → ℕ) p.2 j = p.1 := by
        unfold streamState
        induction p.2.take j with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hs]
      exact Nat.le_add_right _ _)
    (fun _ _ hj => (le_listMax (f := fun g => (indexedPendingGateEncoding g).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))

def gateRequestStreamBudget (d : ℕ) (p : ℕ × List (PendingGate × ℕ)) : ℕ :=
  (gateRequestStreamEncoding p).length +
    (p.2.length + 1) * (gateRequestStreamWidth p + 1) ^ d + 1

theorem computableInO_gateRequestStream :
    ∃ d : ℕ, ComputableInO gateRequestStream gateRequestStreamEncoding
      (encList depthRouteEntryEncoding) (gateRequestStreamBudget d) (gateRequestStreamBudget d) := by
  obtain ⟨c, d, h⟩ := computableInTimeAndSpace_gateRequestStream
  refine ⟨d, ComputableInO.of_bounds h c
    (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)) ?_ ?_⟩
  · intro p
    apply Nat.mul_le_mul_left
    have hm := Nat.le_mul_of_pos_left ((gateRequestStreamWidth p + 1) ^ d) (Nat.succ_pos p.2.length)
    simp only [Nat.succ_eq_add_one] at hm
    unfold gateRequestStreamBudget
    omega
  · exact fun p => (h.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

abbrev GateReplyRenderInput := ℕ × ℕ × List (PendingGate × ℕ) × List (ℕ × ℕ)
abbrev gateReplyRenderInputEncoding := encPair encNat (encPair encNat
  (encPair (encList indexedPendingGateEncoding) (encList depthRouteResultEncoding)))

def gateReplyRenderPrepare (p : GateReplyRenderInput) :
    ℕ × ℕ × List (ℕ × GateReplyRow) :=
  (p.1, p.2.1, p.2.2.1.map gateReplyHeader ++ p.2.2.2.map gateReplyValue)

def gateReplyRenderPrepareBudget (a b : ℕ) (p : GateReplyRenderInput) : ℕ :=
  (gateReplyRenderInputEncoding p).length +
    recordMapBudget indexedPendingGateEncoding a p.2.2.1 +
    recordMapBudget depthRouteResultEncoding b p.2.2.2

theorem computableInO_gateReplyRenderPrepare :
    ∃ a b : ℕ, ComputableInO gateReplyRenderPrepare gateReplyRenderInputEncoding
      gateReplyRenderEncoding (gateReplyRenderPrepareBudget a b) (gateReplyRenderPrepareBudget a b) := by
  obtain ⟨a, hhead⟩ := computableInO_mapRecords computableInPolyTime_gateReplyHeader
  obtain ⟨b, hval⟩ := computableInO_mapRecords computableInPolyTime_gateReplyValue
  let H := encPair (encList indexedPendingGateEncoding) (encList depthRouteResultEncoding)
  let R := encPair encNat H
  have hl := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have hh := hhead.comp' hr.snd'.fst'
  have hv := hval.comp' hr.snd'.snd'
  have h := hl.prod (hr.fst'.prod (hh.listAppend' hv))
  refine ⟨a, b, h.mono 4 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals
    simp only [gateReplyRenderPrepareBudget, gateReplyRenderInputEncoding, H, R,
      indexedPendingGateEncoding]
    omega

theorem computableInO_renderGateReplies :
    ∃ a b c d : ℕ, ComputableInO
      (fun p : GateReplyRenderInput => renderGateReplies p.2.1 p.1 p.2.2.1 p.2.2.2)
      gateReplyRenderInputEncoding (encList liveProgramRecordEncoding)
      (fun p => gateReplyRenderPrepareBudget a b p + gateReplyRenderBudget c d (gateReplyRenderPrepare p))
      (fun p => gateReplyRenderPrepareBudget a b p + gateReplyRenderBudget c d (gateReplyRenderPrepare p)) := by
  obtain ⟨a, b, hp⟩ := computableInO_gateReplyRenderPrepare
  obtain ⟨c, d, hr⟩ := computableInO_gateReplyRender
  exact ⟨a, b, c, d, hr.comp' hp⟩

abbrev IndexedGateLayer := ℕ × ℕ × List (ℕ × ℕ) × List (PendingGate × ℕ)
abbrev indexedGateLayerEncoding := encPair encNat (encPair encNat
  (encPair (encList depthRouteResultEncoding) (encList indexedPendingGateEncoding)))

def indexedGateLayerJoin (p : IndexedGateLayer) : ℕ × List DepthRouteEntry :=
  (p.2.1, p.2.2.1.map depthRoundStored ++ gateRequestStream (p.1, p.2.2.2))

def indexedGateLayerJoinBudget (d : ℕ) (p : IndexedGateLayer) : ℕ :=
  (indexedGateLayerEncoding p).length + gateRequestStreamBudget d (p.1, p.2.2.2)

theorem computableInO_indexedGateLayerJoin :
    ∃ d : ℕ, ComputableInO indexedGateLayerJoin indexedGateLayerEncoding depthRouteSortEncoding
      (indexedGateLayerJoinBudget d) (indexedGateLayerJoinBudget d) := by
  obtain ⟨d, hstream⟩ := computableInO_gateRequestStream
  let H := encPair (encList depthRouteResultEncoding) (encList indexedPendingGateEncoding)
  let R := encPair encNat H
  have hl := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have hw := hr.fst'
  have htable := hr.snd'.fst'
  have hg := hr.snd'.snd'
  have hstored : ComputableInO depthRoundStored depthRouteResultEncoding depthRouteEntryEncoding
      (fun p => (depthRouteResultEncoding p).length)
      (fun p => (depthRouteResultEncoding p).length) := by
    have ha := ComputableInO.fst encNat encNat
    have hb := ComputableInO.snd encNat encNat
    have h := (ha.prod (ComputableInO.some'.comp_linear hb)).prod
      (ComputableInO.const (encMid := encNat) 0)
    exact h.mono 3 (fun _ => by simp only [depthRouteResultEncoding]; omega)
      (fun _ => by simp only [depthRouteResultEncoding]; omega)
  have hs := (computableInO_mapRecords_linear hstored).comp_linear htable
  have hreq := hstream.comp' (hl.prod hg)
  refine ⟨d, (hw.prod (hs.listAppend' hreq)).mono 8 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [indexedGateLayerJoinBudget, indexedGateLayerEncoding, H, R]; omega

def indexedGateLayerRenderInput (p : IndexedGateLayer) : GateReplyRenderInput :=
  (p.1, p.2.1, p.2.2.2, (depthRouteReturnedInput (indexedGateLayerJoin p)).2)

def indexedGateLayerRecords (p : IndexedGateLayer) : List LiveProgramRecord :=
  let r := indexedGateLayerRenderInput p
  renderGateReplies r.2.1 r.1 r.2.2.1 r.2.2.2

theorem computableInO_indexedGateLayerRenderInput :
    ∃ a b d : ℕ, ComputableInO indexedGateLayerRenderInput indexedGateLayerEncoding
      gateReplyRenderInputEncoding
      (fun p => (indexedGateLayerEncoding p).length + indexedGateLayerJoinBudget d p +
        depthRouteFetchBudget a b (indexedGateLayerJoin p))
      (fun p => (indexedGateLayerEncoding p).length + indexedGateLayerJoinBudget d p +
        depthRouteFetchBudget a b (indexedGateLayerJoin p)) := by
  obtain ⟨d, hj⟩ := computableInO_indexedGateLayerJoin
  obtain ⟨a, b, hf⟩ := computableInO_depthRouteReturnedInput
  let H := encPair (encList depthRouteResultEncoding) (encList indexedPendingGateEncoding)
  let R := encPair encNat H
  have hl := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have ha := ((hf.comp' hj).snd')
  have h := hl.prod (hr.fst'.prod (hr.snd'.snd'.prod ha))
  refine ⟨a, b, d, h.mono 4 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [indexedGateLayerEncoding, H, R]; omega

def indexedGateLayerBudget (a b c d e f g : ℕ) (p : IndexedGateLayer) : ℕ :=
  (indexedGateLayerEncoding p).length + indexedGateLayerJoinBudget c p +
    depthRouteFetchBudget a b (indexedGateLayerJoin p) +
    gateReplyRenderPrepareBudget d e (indexedGateLayerRenderInput p) +
    gateReplyRenderBudget f g (gateReplyRenderPrepare (indexedGateLayerRenderInput p))

theorem computableInO_indexedGateLayerRecords :
    ∃ a b c d e f g : ℕ, ComputableInO indexedGateLayerRecords indexedGateLayerEncoding
      (encList liveProgramRecordEncoding) (indexedGateLayerBudget a b c d e f g)
      (indexedGateLayerBudget a b c d e f g) := by
  obtain ⟨a, b, c, hi⟩ := computableInO_indexedGateLayerRenderInput
  obtain ⟨d, e, f, g, hr⟩ := computableInO_renderGateReplies
  refine ⟨a, b, c, d, e, f, g, (hr.comp' hi).mono 1 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [indexedGateLayerBudget]; omega

theorem indexedGateLayerRecords_eq (width layer : ℕ) (live : List ℕ)
    (gs : List (PendingGate × ℕ)) :
    indexedGateLayerRecords (layer, width, live.zipIdx 0, gs) =
      produceGateReplyRows width layer live gs := rfl

abbrev GateLayerInput := ℕ × ℕ × List ℕ × List PendingGate
abbrev gateLayerInputEncoding :=
  encPair encNat (encPair encNat (encPair (encList encNat) (encList pendingGateEncoding)))

def indexGateLayer (p : GateLayerInput) : IndexedGateLayer :=
  (p.1, p.2.1, p.2.2.1.zipIdx 0, p.2.2.2.zipIdx 0)

def indexGateLayerBudget (a b : ℕ) (p : GateLayerInput) : ℕ :=
  (gateLayerInputEncoding p).length + binaryIndexBudget encNat a (0, p.2.2.1) +
    binaryIndexBudget pendingGateEncoding b (0, p.2.2.2)

theorem computableInO_indexGateLayer :
    ∃ a b : ℕ, ComputableInO indexGateLayer gateLayerInputEncoding indexedGateLayerEncoding
      (indexGateLayerBudget a b) (indexGateLayerBudget a b) := by
  obtain ⟨a, ha⟩ := computableInO_binaryIndex encNat
  obtain ⟨b, hb⟩ := computableInO_binaryIndex pendingGateEncoding
  let R := encPair encNat (encPair (encList encNat) (encList pendingGateEncoding))
  have hl := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have zero := ComputableInO.const (encIn := gateLayerInputEncoding) (encMid := encNat) 0
  have hleft := ha.comp' (zero.prod hr.snd'.fst')
  have hright := hb.comp' (zero.prod hr.snd'.snd')
  refine ⟨a, b, (hl.prod (hr.fst'.prod (hleft.prod hright))).mono 8 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [indexGateLayerBudget, gateLayerInputEncoding, R]; omega

theorem computableInO_produceGateReplyRows :
    ∃ a b c d e f g h i : ℕ, ComputableInO
      (fun p : GateLayerInput => produceGateReplyRows p.2.1 p.1 p.2.2.1 (p.2.2.2.zipIdx 0))
      gateLayerInputEncoding (encList liveProgramRecordEncoding)
      (fun p => indexGateLayerBudget a b p + indexedGateLayerBudget c d e f g h i (indexGateLayer p))
      (fun p => indexGateLayerBudget a b p + indexedGateLayerBudget c d e f g h i (indexGateLayer p)) := by
  obtain ⟨a, b, hi⟩ := computableInO_indexGateLayer
  obtain ⟨c, d, e, f, g, h, i, hr⟩ := computableInO_indexedGateLayerRecords
  refine ⟨a, b, c, d, e, f, g, h, i, (hr.comp' hi).of_enc_eq ?_⟩
  intro p
  exact congrArg (encList liveProgramRecordEncoding)
    (indexedGateLayerRecords_eq p.2.1 p.1 p.2.2.1 (p.2.2.2.zipIdx 0)).symm

theorem gateRequestStream_length (layer : ℕ) (gs : List (PendingGate × ℕ)) :
    (gateRequestStream (layer, gs)).length = 2 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (gateReplyRequests layer g ++ gateRequestStream (layer, gs)).length =
      2 * (gs.length + 1)
    rw [List.length_append, ih]
    change 2 + 2 * gs.length = _
    omega

theorem indexedGateLayerJoin_length (p : IndexedGateLayer) :
    (indexedGateLayerJoin p).2.length = p.2.2.1.length + 2 * p.2.2.2.length := by
  simp only [indexedGateLayerJoin, List.length_append, List.length_map, gateRequestStream_length]

theorem gateReplyRenderPrepare_length (p : GateReplyRenderInput) :
    (gateReplyRenderPrepare p).2.2.length = p.2.2.1.length + p.2.2.2.length := by
  simp [gateReplyRenderPrepare]

theorem gateReplySortedScanInput_length (p : ℕ × ℕ × List (ℕ × GateReplyRow)) :
    (gateReplySortedScanInput p).2.length = p.2.2.length := by
  unfold gateReplySortedScanInput sortGateReplyRows
  rw [List.length_map, (sortKeyedGateReplyRows_perm p.2).length_eq]

theorem indexedGateLayerRenderInput_reply_length (width layer : ℕ) (live : List ℕ)
    (gs : List (PendingGate × ℕ)) (hn : live.Nodup)
    (hc : ∀ second g, g ∈ gs → pendingGateLane second layer g.1 ∈ live)
    (hw : ∀ e ∈ (indexedGateLayerJoin (layer, width, live.zipIdx 0, gs)).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width) :
    (indexedGateLayerRenderInput (layer, width, live.zipIdx 0, gs)).2.2.2.length = 2 * gs.length := by
  have h := (produceGateReplyRows_replies width layer live gs hn hc hw).length_eq
  change (depthRouteReturnedInput (width, (live.zipIdx 0).map depthRoundStored ++
    gs.flatMap (gateReplyRequests layer))).2.length = _
  rw [h]
  have he (xs : List (PendingGate × ℕ)) :
      (xs.flatMap (gateReplyExpectedPair layer live.idxOf)).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons g xs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      change 2 + 2 * xs.length = 2 * (xs.length + 1)
      omega
  exact he gs

theorem gateReplyReturned_width (width layer : ℕ) (live : List ℕ)
    (gs : List (PendingGate × ℕ)) (hn : live.Nodup)
    (hc : ∀ second g, g ∈ gs → pendingGateLane second layer g.1 ∈ live)
    (hw : ∀ e ∈ (indexedGateLayerJoin (layer, width, live.zipIdx 0, gs)).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hk : ∀ g ∈ gs, (encNat (3 * g.2 + 2)).length ≤ width) :
    ∀ r ∈ (indexedGateLayerRenderInput (layer, width, live.zipIdx 0, gs)).2.2.2,
      (depthRouteResultEncoding r).length ≤ 2 * width + 1 + (encNat live.length).length := by
  have hp := produceGateReplyRows_replies width layer live gs hn hc hw
  intro r hr
  have h := hp.mem_iff.mp hr
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp h
  simp only [gateReplyExpectedPair, List.mem_cons, List.not_mem_nil, or_false] at he
  have hb (a : ℕ) : (encNat (live.idxOf a)).length ≤ (encNat live.length).length :=
    length_encNat_mono List.idxOf_le_length
  have h₁ : (encNat (3 * g.2 + 1)).length ≤ width :=
    (length_encNat_mono (by omega)).trans (hk g hg)
  have h₂ := hk g hg
  have ha := hb (pendingGateLane false layer g.1)
  have hb' := hb (pendingGateLane true layer g.1)
  rcases he with rfl | rfl <;> simp only [depthRouteResultEncoding, length_encPair] <;> omega

theorem indexedGateLayerJoin_rowWidth (layer width : ℕ) (live : List ℕ)
    (gs : List (PendingGate × ℕ))
    (ha : ∀ a ∈ live, (encNat a).length ≤ width)
    (hc : ∀ second g, g ∈ gs → pendingGateLane second layer g.1 ∈ live)
    (hk : ∀ g ∈ gs, (encNat (3 * g.2 + 2)).length ≤ width) :
    ∀ r ∈ (indexedGateLayerJoin (layer, width, live.zipIdx 0, gs)).2,
      (depthRouteEntryEncoding r).length ≤ 5 * width + 2 * (encNat live.length).length + 11 := by
  intro r hr
  change r ∈ (live.zipIdx 0).map depthRoundStored ++ gs.flatMap (gateReplyRequests layer) at hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨⟨a, i⟩, hi, rfl⟩ := List.mem_map.mp h
    have ha' := ha a (List.fst_mem_of_mem_zipIdx hi)
    have hi' := length_encNat_mono (List.mem_zipIdx' hi).1.le
    simp only [depthRoundStored, depthRouteEntryEncoding, depthFetchEntryEncoding, length_encPair,
      encOption_some, List.length_cons]
    have hzero : (encNat 0).length = 0 := rfl
    omega
  · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp h
    have h₁ := ha _ (hc false g hg)
    have h₂ := ha _ (hc true g hg)
    have hfirst : (encNat (3 * g.2 + 1)).length ≤ width :=
      (length_encNat_mono (by omega)).trans (hk g hg)
    have hlast := hk g hg
    simp only [gateReplyRequests, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [depthRoundRequest, depthRouteEntryEncoding, depthFetchEntryEncoding, length_encPair,
        encOption_none, List.length_nil] <;> omega

theorem binaryKeyRadixBudget_le {α : Type} (E : α ↪ List Bool) (key : α → ℕ)
    (d : ℕ) (p : ℕ × List α) (W : ℕ)
    (hw : p.1 ≤ W) (hr : ∀ r ∈ p.2, (E r).length ≤ W)
    (hkey : ∀ r ∈ p.2, (encNat (key r)).length ≤ W) :
    (encPair encNat (encList E) p).length +
      frontierRadixSortBudget E d (p.1, p.2.map fun e => (encNat (key e), e)) ≤
      10 * ((p.2.length + 1) * (4 * W + 5) ^ (max d 1 + 1)) := by
  let B := 4 * W + 5
  let rs := ((p.1, p.2.map fun e => (encNat (key e), e))).2
  let A := (p.2.length + 1) * B ^ (max d 1)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hpow : B ≤ B ^ (max d 1) := Nat.le_self_pow (by omega) _
  have hn : rs.length = p.2.length := List.length_map ..
  have hwidth : (encNat p.1).length ≤ W + 1 := by
    exact ((length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := p.1))).trans
      (Nat.le_succ _)).trans (Nat.add_le_add_right hw 1)
  have htag : ∀ r ∈ rs, (frontierRadixRecordEncoding E r).length ≤ 3 * W + 1 := by
    intro r hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have hd := hr e he
    have hk := hkey e he
    change (encPair encBits E (encNat (key e), e)).length ≤ _
    rw [length_encPair]
    simp only [encBits_apply]
    omega
  have hbase : frontierRadixWidth E ((p.1, p.2.map fun e => (encNat (key e), e))) + 1 ≤ B := by
    have hm : listMax (fun r => (frontierRadixRecordEncoding E r).length) rs ≤ 3 * W + 1 :=
      listMax_le htag
    change (encNat p.1).length + listMax (fun r => (frontierRadixRecordEncoding E r).length) rs + 1 ≤ B
    dsimp only [B]
    omega
  have hlist := length_encList_le (frontierRadixRecordEncoding E) rs htag
  rw [hn] at hlist
  have henc : (encPair encNat (encList E) p).length ≤ 2 * A := by
    have h := length_encList_le E p.2 hr
    have hk : 2 * W + 1 ≤ B ^ (max d 1) := (by dsimp [B]; omega : 2 * W + 1 ≤ B).trans hpow
    have hm := Nat.mul_le_mul_left p.2.length hk
    rw [length_encPair]
    change 2 * (encNat p.1).length + 1 + (encList E p.2).length ≤ _
    unfold A
    rw [Nat.add_mul]
    change 4 * W + 5 ≤ B ^ (max d 1) at hpow
    omega
  have hpass : frontierRadixPassBudget E d ((p.1, p.2.map fun e => (encNat (key e), e))) + 1 ≤ 4 * A := by
    have hm : p.2.length * (2 * (3 * W + 1) + 1) ≤ 2 * A := by
      unfold A
      calc
        _ ≤ (p.2.length + 1) * (2 * B ^ (max d 1)) :=
          Nat.mul_le_mul (by omega) (by change 4 * W + 5 ≤ B ^ (max d 1) at hpow; omega)
        _ = _ := by ring
    have ht : (p.2.length + 1) * (frontierRadixWidth E ((p.1, p.2.map fun e => (encNat (key e), e))) + 1) ^ d ≤ A :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbase _).trans
        (Nat.pow_le_pow_right hB (le_max_left _ _)))
    have ha : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by unfold A B; positivity)
    change (encList (frontierRadixRecordEncoding E) rs).length +
      (rs.length + 1) * _ + 1 ≤ _
    rw [hn]
    omega
  have hsort : frontierRadixSortBudget E d ((p.1, p.2.map fun e => (encNat (key e), e))) ≤ 4 * (A * B) := by
    calc
      _ ≤ B * (4 * A) := Nat.mul_le_mul (by dsimp [B]; omega) hpass
      _ = _ := by ring
  have ha : A ≤ A * B := Nat.le_mul_of_pos_right _ hB
  have ht : A * B = (p.2.length + 1) * B ^ (max d 1 + 1) := by
    rw [pow_succ, ← Nat.mul_assoc]
  change (encPair encNat (encList E) p).length + frontierRadixSortBudget E d ((p.1, p.2.map fun e => (encNat (key e), e))) ≤ _
  rw [← show A * B = (p.2.length + 1) * (4 * W + 5) ^ (max d 1 + 1) from ht]
  omega

theorem gateReplySortBudget_le (d : ℕ) (p : ℕ × List (ℕ × GateReplyRow)) (W : ℕ)
    (hw : p.1 ≤ W) (hr : ∀ r ∈ p.2, (keyedGateReplyEncoding r).length ≤ W) :
    gateReplySortBudget d p ≤
      10 * ((p.2.length + 1) * (4 * W + 5) ^ (max d 1 + 1)) := by
  apply binaryKeyRadixBudget_le keyedGateReplyEncoding Prod.fst d p W hw hr
  intro r hm
  have h := hr r hm
  rw [show (keyedGateReplyEncoding r).length =
    2 * (encNat r.1).length + 1 + (gateReplyRowEncoding r.2).length from length_encPair r] at h
  omega

theorem gateReplyScanBudget_le (d : ℕ) (p : GateReplyState × List GateReplyRow) (W : ℕ)
    (hs : (gateReplyStateEncoding p.1).length ≤ W)
    (hr : ∀ r ∈ p.2, (gateReplyRowEncoding r).length ≤ W) :
    gateReplyScanBudget d p ≤
      3 * ((p.2.length + 1) * (4 * W + 1) ^ max d 1) := by
  let B := 4 * W + 1
  let M := B ^ max d 1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hBM : B ≤ M := Nat.le_self_pow (by omega) _
  have hs' : gateReplyScanWidth p + 1 ≤ B := by
    have hm : gateReplyMaxWidth p.2 ≤ W := listMax_le hr
    unfold gateReplyScanWidth B
    omega
  have hp : (gateReplyScanWidth p + 1) ^ d ≤ M :=
    (Nat.pow_le_pow_left hs' _).trans (Nat.pow_le_pow_right hB (le_max_left _ _))
  have hlist := length_encList_le gateReplyRowEncoding p.2 hr
  have hM : 2 * W + 1 ≤ M := (show 2 * W + 1 ≤ B by dsimp [B]; omega).trans hBM
  have henc : (gateReplyScanEncoding p).length ≤ (p.2.length + 1) * M := by
    change (encPair gateReplyStateEncoding (encList gateReplyRowEncoding) p).length ≤ _
    rw [length_encPair, Nat.add_mul]
    have hm := Nat.mul_le_mul_left p.2.length hM
    omega
  have hq : 1 ≤ (p.2.length + 1) * M :=
    Nat.mul_le_mul (Nat.succ_pos _) (hB.trans hBM)
  have ht := Nat.mul_le_mul_left (p.2.length + 1) hp
  change _ ≤ 3 * ((p.2.length + 1) * M)
  unfold gateReplyScanBudget
  omega

theorem gateReplySortedScanInput_rowWidth (p : ℕ × ℕ × List (ℕ × GateReplyRow)) (W : ℕ)
    (hr : ∀ r ∈ p.2.2, (keyedGateReplyEncoding r).length ≤ W) :
    ∀ r ∈ (gateReplySortedScanInput p).2, (gateReplyRowEncoding r).length ≤ W := by
  intro r hm
  change r ∈ (sortKeyedGateReplyRows p.2).map Prod.snd at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have h := hr e ((sortKeyedGateReplyRows_perm p.2).mem_iff.mp he)
  simp only [keyedGateReplyEncoding, length_encPair] at h
  simp only [gateReplyRowEncoding, length_encPair]
  omega

theorem gateReplyRenderBudget_le (a b : ℕ) (p : ℕ × ℕ × List (ℕ × GateReplyRow)) (W : ℕ)
    (hw : p.2.1 ≤ W)
    (hs : (gateReplyStateEncoding (gateReplySortedScanInput p).1).length ≤ W)
    (hr : ∀ r ∈ p.2.2, (keyedGateReplyEncoding r).length ≤ W) :
    gateReplyRenderBudget a b p ≤
      15 * ((p.2.2.length + 1) * (4 * W + 5) ^ max (max a 1 + 1) (max b 1)) := by
  let base := 4 * W + 5
  let exponent := max (max a 1 + 1) (max b 1)
  let bound := (p.2.2.length + 1) * base ^ exponent
  have hbase : 1 ≤ base := by dsimp [base]; omega
  have hpow : base ≤ base ^ exponent := Nat.le_self_pow (by dsimp [exponent]; omega) _
  have hsort := gateReplySortBudget_le a p.2 W hw hr
  have hsort' : gateReplySortBudget a p.2 ≤ 10 * bound :=
    hsort.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hbase (le_max_left _ _))))
  have hscan := gateReplyScanBudget_le b (gateReplySortedScanInput p) W hs
    (gateReplySortedScanInput_rowWidth p W hr)
  rw [gateReplySortedScanInput_length] at hscan
  have hscan' : gateReplyScanBudget b (gateReplySortedScanInput p) ≤ 3 * bound :=
    hscan.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by dsimp [base]; omega) _).trans
        (Nat.pow_le_pow_right hbase (le_max_right _ _)))))
  have hwidth : (encNat p.2.1).length ≤ W := by
    exact (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := p.2.1))).trans hw
  have hlayer : (encNat p.1).length ≤ W := by
    change (encPair encNat (encPair pendingGateEncoding encNat)
      (p.1, (0, 0, 0, none, []), 0)).length ≤ W at hs
    rw [length_encPair] at hs
    dsimp only at hs
    omega
  have hlist := length_encList_le keyedGateReplyEncoding p.2.2 hr
  have henc : (gateReplyRenderEncoding p).length ≤ 2 * bound := by
    simp only [gateReplyRenderEncoding, gateReplySortEncoding, length_encPair]
    unfold bound
    rw [Nat.add_mul]
    change 4 * W + 5 ≤ base ^ exponent at hpow
    have hm := Nat.mul_le_mul_left p.2.2.length (show 2 * W + 1 ≤ base ^ exponent by omega)
    omega
  change _ ≤ 15 * bound
  unfold gateReplyRenderBudget
  omega

theorem gateReplyHeader_width (g : PendingGate × ℕ) (W : ℕ)
    (hg : (indexedPendingGateEncoding g).length ≤ W)
    (hi : (encNat (3 * g.2)).length ≤ W) :
    (keyedGateReplyEncoding (gateReplyHeader g)).length ≤ 4 * W + 8 := by
  simp only [indexedPendingGateEncoding, length_encPair] at hg
  have hb : (encBool false).length = 1 := rfl
  have hz : (encNat 0).length = 0 := rfl
  simp only [keyedGateReplyEncoding, gateReplyHeader, gateReplyRowEncoding, length_encPair,
    encOption_some, List.length_cons, Prod.fst, Prod.snd]
  omega

theorem gateReplyValue_width (r : ℕ × ℕ) (W : ℕ)
    (hr : (depthRouteResultEncoding r).length ≤ W) :
    (keyedGateReplyEncoding (gateReplyValue r)).length ≤ 4 * W + 8 := by
  simp only [depthRouteResultEncoding, length_encPair] at hr
  have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  simp only [keyedGateReplyEncoding, gateReplyValue, gateReplyRowEncoding, length_encPair,
    encOption_none, List.length_nil, List.length_cons, Prod.fst, Prod.snd, hb]
  omega

theorem gateReplyRenderPrepare_rowWidth (p : GateReplyRenderInput) (W : ℕ)
    (hg : ∀ g ∈ p.2.2.1, (indexedPendingGateEncoding g).length ≤ W)
    (hi : ∀ g ∈ p.2.2.1, (encNat (3 * g.2)).length ≤ W)
    (hr : ∀ r ∈ p.2.2.2, (depthRouteResultEncoding r).length ≤ W) :
    ∀ r ∈ (gateReplyRenderPrepare p).2.2, (keyedGateReplyEncoding r).length ≤ 4 * W + 8 := by
  intro r hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨g, hmem, hrow⟩ := List.mem_map.mp h
    rw [← hrow]
    exact gateReplyHeader_width g W (hg g hmem) (hi g hmem)
  · obtain ⟨reply, hmem, hrow⟩ := List.mem_map.mp h
    rw [← hrow]
    exact gateReplyValue_width reply W (hr reply hmem)

theorem gateReplyRenderPrepareBudget_le (a b : ℕ) (p : GateReplyRenderInput) (W : ℕ)
    (hl : (encNat p.1).length ≤ W) (hw : (encNat p.2.1).length ≤ W)
    (hg : ∀ g ∈ p.2.2.1, (indexedPendingGateEncoding g).length ≤ W)
    (hr : ∀ r ∈ p.2.2.2, (depthRouteResultEncoding r).length ≤ W) :
    gateReplyRenderPrepareBudget a b p ≤
      15 * ((p.2.2.1.length + p.2.2.2.length + 1) * (W + 1) ^ max 1 (max a b)) := by
  let D := max 1 (max a b)
  let B := (W + 1) ^ D
  let N := p.2.2.1.length + p.2.2.2.length + 1
  have hB : W + 1 ≤ B := Nat.le_self_pow (by omega) _
  have hwidth (k : ℕ) (hk : k ≤ W) : k + 1 ≤ W + 1 := Nat.add_le_add_right hk 1
  have hmap (e : ℕ) (he : e ≤ max a b) : (W + 1) ^ max e 1 ≤ B := by
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (max_le (he.trans (le_max_right _ _)) (le_max_left _ _))
  have hgs : recordMapBudget indexedPendingGateEncoding a p.2.2.1 ≤ 3 * (N * B) :=
    (recordMapBudget_le _ _ _ (Nat.succ_pos _) (fun g h => hwidth _ (hg g h))).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by dsimp [N]; omega) (hmap a (le_max_left _ _))))
  have hrs : recordMapBudget depthRouteResultEncoding b p.2.2.2 ≤ 3 * (N * B) :=
    (recordMapBudget_le _ _ _ (Nat.succ_pos _) (fun r h => hwidth _ (hr r h))).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by dsimp [N]; omega) (hmap b (le_max_right _ _))))
  have hgl := length_encList_le indexedPendingGateEncoding p.2.2.1 hg
  have hrl := length_encList_le depthRouteResultEncoding p.2.2.2 hr
  have henc : (gateReplyRenderInputEncoding p).length ≤ 9 * (N * B) := by
    simp only [gateReplyRenderInputEncoding, length_encPair]
    have hgm := Nat.mul_le_mul_left p.2.2.1.length (show 2 * W + 1 ≤ 2 * B by omega)
    have hrm := Nat.mul_le_mul_left p.2.2.2.length (show 2 * W + 1 ≤ 2 * B by omega)
    rw [show N * B = p.2.2.1.length * B + p.2.2.2.length * B + B by unfold N; ring]
    rw [Nat.mul_comm p.2.2.1.length (2 * B), Nat.mul_assoc] at hgm
    rw [Nat.mul_comm p.2.2.2.length (2 * B), Nat.mul_assoc] at hrm
    rw [Nat.mul_comm B p.2.2.1.length] at hgm
    rw [Nat.mul_comm B p.2.2.2.length] at hrm
    omega
  change _ ≤ 15 * (N * B)
  unfold gateReplyRenderPrepareBudget
  omega

theorem renderGateRepliesBudget_le (a b c d : ℕ) (p : GateReplyRenderInput) (W : ℕ)
    (hl : (encNat p.1).length ≤ W) (hw : p.2.1 ≤ W)
    (hs : (gateReplyStateEncoding (gateReplySortedScanInput (gateReplyRenderPrepare p)).1).length ≤
      4 * W + 8)
    (hg : ∀ g ∈ p.2.2.1, (indexedPendingGateEncoding g).length ≤ W)
    (hi : ∀ g ∈ p.2.2.1, (encNat (3 * g.2)).length ≤ W)
    (hr : ∀ r ∈ p.2.2.2, (depthRouteResultEncoding r).length ≤ W) :
    gateReplyRenderPrepareBudget a b p + gateReplyRenderBudget c d (gateReplyRenderPrepare p) ≤
      30 * ((p.2.2.1.length + p.2.2.2.length + 1) *
        (16 * W + 37) ^ max (max 1 (max a b)) (max (max c 1 + 1) (max d 1))) := by
  let P := max 1 (max a b)
  let R := max (max c 1 + 1) (max d 1)
  let N := p.2.2.1.length + p.2.2.2.length + 1
  let B := 16 * W + 37
  have hbase : 1 ≤ B := by dsimp [B]; omega
  have hwidth : (encNat p.2.1).length ≤ W :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := p.2.1))).trans hw
  have hp := gateReplyRenderPrepareBudget_le a b p W hl hwidth hg hr
  have hb₁ : W + 1 ≤ B := by dsimp [B]; omega
  have hp' : gateReplyRenderPrepareBudget a b p ≤ 15 * (N * B ^ max P R) :=
    hp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hb₁ P).trans (Nat.pow_le_pow_right hbase (le_max_left _ _)))))
  have hrender := gateReplyRenderBudget_le c d (gateReplyRenderPrepare p) (4 * W + 8)
    (show p.2.1 ≤ 4 * W + 8 by omega) hs (gateReplyRenderPrepare_rowWidth p W hg hi hr)
  rw [gateReplyRenderPrepare_length] at hrender
  have he : 4 * (4 * W + 8) + 5 = B := by unfold B; omega
  rw [he] at hrender
  have hr' : gateReplyRenderBudget c d (gateReplyRenderPrepare p) ≤ 15 * (N * B ^ max P R) :=
    hrender.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hbase (le_max_right _ _))))
  change _ ≤ 30 * (N * B ^ max P R)
  omega

theorem depthRouteFetchBudget_le (a b : ℕ) (p : ℕ × List DepthRouteEntry) (W : ℕ)
    (hw : p.1 ≤ W)
    (hr : ∀ r ∈ p.2, (depthRouteEntryEncoding r).length ≤ W)
    (hk : ∀ r ∈ p.2, (encNat (depthFetchKey r.1)).length ≤ W) :
    depthRouteFetchBudget a b p ≤
      35 * ((p.2.length + 1) * (4 * W + 5) ^ max (max a 1 + 1) (max b 1)) := by
  let base := 4 * W + 5
  let exponent := max (max a 1 + 1) (max b 1)
  let bound := (p.2.length + 1) * base ^ exponent
  have hbase : 1 ≤ base := by dsimp [base]; omega
  have hpow : base ≤ base ^ exponent := Nat.le_self_pow (by dsimp [exponent]; omega) _
  have hsort : (depthRouteSortEncoding p).length +
      frontierRadixSortBudget depthRouteEntryEncoding a (depthRouteRadixInput p) ≤ 10 * bound :=
    (binaryKeyRadixBudget_le depthRouteEntryEncoding (fun r => depthFetchKey r.1) a p W hw hr hk).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hbase (le_max_left _ _))))
  let sorted := depthRouteSorted p
  have hsorted : ∀ r ∈ sorted, (depthRouteEntryEncoding r).length ≤ W :=
    fun r hm => hr r ((depthRouteSorted_perm p).mem_iff.mp hm)
  have hlen : sorted.length = p.2.length := (depthRouteSorted_perm p).length_eq
  have hlist := length_encList_le depthRouteEntryEncoding sorted hsorted
  rw [hlen] at hlist
  have hnone : (depthFetchStateEncoding none).length ≤ 2 := by decide
  have hwidth : depthRouteWidth (depthRouteSortedInput p) + 1 ≤ base := by
    have hm : listMax (fun r => (depthRouteEntryEncoding r).length) sorted ≤ W := listMax_le hsorted
    change (depthFetchStateEncoding none).length +
      listMax (fun r => (depthRouteEntryEncoding r).length) sorted + 1 ≤ 4 * W + 5
    omega
  have hterm : (p.2.length + 1) * (depthRouteWidth (depthRouteSortedInput p) + 1) ^ b ≤ bound :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hwidth _).trans
      (Nat.pow_le_pow_right hbase ((le_max_left b 1).trans (le_max_right _ _))))
  have henc : (depthRouteInputEncoding (depthRouteSortedInput p)).length ≤ 3 * bound := by
    change (encPair depthFetchStateEncoding (encList depthRouteEntryEncoding) (none, sorted)).length ≤ _
    rw [length_encPair]
    change 2 * (depthFetchStateEncoding none).length + 1 +
      (encList depthRouteEntryEncoding sorted).length ≤ _
    unfold bound
    rw [Nat.add_mul]
    change 4 * W + 5 ≤ base ^ exponent at hpow
    have hm := Nat.mul_le_mul_left p.2.length (show 2 * W + 1 ≤ base ^ exponent by omega)
    omega
  have hb : 1 ≤ bound := Nat.mul_le_mul (Nat.succ_pos _) (hbase.trans hpow)
  have hf : depthRouteBudget b (depthRouteSortedInput p) ≤ 5 * bound := by
    unfold depthRouteBudget
    change _ + ((sorted.length + 1) * _) + 1 ≤ _
    rw [hlen]
    omega
  change _ ≤ 35 * bound
  unfold depthRouteFetchBudget
  omega

theorem indexedGateLayerJoinBudget_le (d : ℕ) (p : IndexedGateLayer) (W : ℕ)
    (hl : (encNat p.1).length ≤ W) (hw : (encNat p.2.1).length ≤ W)
    (ht : ∀ r ∈ p.2.2.1, (depthRouteResultEncoding r).length ≤ W)
    (hg : ∀ g ∈ p.2.2.2, (indexedPendingGateEncoding g).length ≤ W) :
    (indexedGateLayerEncoding p).length + indexedGateLayerJoinBudget d p ≤
      24 * ((p.2.2.1.length + p.2.2.2.length + 1) * (2 * W + 1) ^ max d 1) := by
  let rows := p.2.2.1.length + p.2.2.2.length + 1
  let B := 2 * W + 1
  let M := B ^ (max d 1)
  let N := rows * M
  have hB : 1 ≤ B := Nat.succ_pos _
  have hBM : B ≤ M := Nat.le_self_pow (by omega) _
  have hwidth : gateRequestStreamWidth (p.1, p.2.2.2) + 1 ≤ B := by
    have hs : listMax (fun g => (indexedPendingGateEncoding g).length) p.2.2.2 ≤ W := listMax_le hg
    change (encNat p.1).length + listMax (fun g => (indexedPendingGateEncoding g).length) p.2.2.2 + 1 ≤
      2 * W + 1
    omega
  have ht' := length_encList_le depthRouteResultEncoding p.2.2.1 ht
  have hg' := length_encList_le indexedPendingGateEncoding p.2.2.2 hg
  have hm₁ := Nat.mul_le_mul_left p.2.2.1.length hBM
  have hm₂ := Nat.mul_le_mul_left p.2.2.2.length hBM
  change 2 * W + 1 ≤ M at hBM
  change p.2.2.1.length * (2 * W + 1) ≤ _ at hm₁
  change p.2.2.2.length * (2 * W + 1) ≤ _ at hm₂
  have hN : N = p.2.2.1.length * M + p.2.2.2.length * M + M := by
    unfold N rows
    ring
  have henc : (indexedGateLayerEncoding p).length ≤ 8 * N := by
    simp only [indexedGateLayerEncoding, length_encPair]
    rw [hN]
    omega
  have hstream : (gateRequestStreamEncoding (p.1, p.2.2.2)).length ≤ N := by
    simp only [gateRequestStreamEncoding, length_encPair]
    rw [hN]
    omega
  have hpow : (gateRequestStreamWidth (p.1, p.2.2.2) + 1) ^ d ≤ M :=
    (Nat.pow_le_pow_left hwidth _).trans (Nat.pow_le_pow_right hB (le_max_left _ _))
  have hterm : (p.2.2.2.length + 1) * (gateRequestStreamWidth (p.1, p.2.2.2) + 1) ^ d ≤ N :=
    Nat.mul_le_mul (by unfold rows; omega) hpow
  have hpos : 1 ≤ N := by rw [hN]; omega
  change _ ≤ 24 * N
  unfold indexedGateLayerJoinBudget gateRequestStreamBudget
  change _ + (_ + ((gateRequestStreamEncoding (p.1, p.2.2.2)).length +
    (p.2.2.2.length + 1) * _ + 1)) ≤ _
  omega

theorem indexedGateLayerBudget_le (a b c d e f g : ℕ) (width layer : ℕ) (live : List ℕ)
    (gs : List (PendingGate × ℕ)) (W : ℕ)
    (hn : live.Nodup) (hc : ∀ second gate, gate ∈ gs → pendingGateLane second layer gate.1 ∈ live)
    (hw : ∀ r ∈ (indexedGateLayerJoin (layer, width, live.zipIdx 0, gs)).2.map Prod.fst,
      (encNat (depthFetchKey r)).length ≤ width)
    (hk : ∀ gate ∈ gs, (encNat (3 * gate.2 + 2)).length ≤ width)
    (hl : (encNat layer).length ≤ W) (hwidth : width ≤ W)
    (hsize : (encNat live.length).length ≤ W)
    (ha : ∀ n ∈ live, (encNat n).length ≤ width)
    (hg : ∀ gate ∈ gs, (indexedPendingGateEncoding gate).length ≤ W) :
    indexedGateLayerBudget a b c d e f g (layer, width, live.zipIdx 0, gs) ≤
      200 * ((live.length + gs.length + 1) * (112 * W + 213) ^
        max (max c 1) (max (max (max a 1 + 1) (max b 1))
          (max (max 1 (max d e)) (max (max f 1 + 1) (max g 1))))) := by
  let p : IndexedGateLayer := (layer, width, live.zipIdx 0, gs)
  let V := 7 * W + 11
  let B := 16 * V + 37
  let P := max c 1
  let J := max (max a 1 + 1) (max b 1)
  let R := max (max 1 (max d e)) (max (max f 1 + 1) (max g 1))
  let D := max P (max J R)
  let N := live.length + gs.length + 1
  let M := N * B ^ D
  have hB : 1 ≤ B := by unfold B V; omega
  have hW : W ≤ V := by unfold V; omega
  have hpow (base exp : ℕ) (hb : base ≤ B) (he : exp ≤ D) :
      base ^ exp ≤ B ^ D := (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right hB he)
  have hnum : (encNat width).length ≤ V :=
    ((length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width))).trans hwidth).trans hW
  have ht : ∀ r ∈ live.zipIdx 0, (depthRouteResultEncoding r).length ≤ V := by
    intro r hr
    have h₁ := ha r.1 (List.fst_mem_of_mem_zipIdx hr)
    have h₂ := (length_encNat_mono (List.mem_zipIdx' (show (r.1, r.2) ∈ live.zipIdx 0 from hr)).1.le).trans hsize
    simp only [depthRouteResultEncoding, length_encPair]
    unfold V
    omega
  have hp := indexedGateLayerJoinBudget_le c p V (hl.trans hW) hnum ht
    (fun gate hm => (hg gate hm).trans hW)
  have hp' : (indexedGateLayerEncoding p).length + indexedGateLayerJoinBudget c p ≤ 24 * M := by
    change _ ≤ 24 * (N * B ^ D)
    apply hp.trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul
    · simp [p, N]
    · exact hpow _ _ (by unfold B; omega) (le_max_left _ _)
  let q := indexedGateLayerJoin p
  have hj := depthRouteFetchBudget_le a b q V (hwidth.trans hW)
    (fun r hm => (indexedGateLayerJoin_rowWidth layer width live gs ha hc hk r hm).trans
      (by unfold V; omega))
    (fun r hm => ((hw r.1) (List.mem_map.mpr ⟨r, hm, rfl⟩)).trans (hwidth.trans hW))
  have hj' : depthRouteFetchBudget a b q ≤ 70 * M := by
    rw [show 70 * M = 35 * (2 * N * B ^ D) by unfold M; ring]
    apply hj.trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul
    · rw [show q.2.length = live.length + 2 * gs.length by
        rw [show q = indexedGateLayerJoin p from rfl, indexedGateLayerJoin_length]
        simp [p]]
      unfold N
      omega
    · exact hpow _ _ (by unfold B; omega) ((le_max_left J R).trans (le_max_right P _))
  let render := indexedGateLayerRenderInput p
  have hs : (gateReplyStateEncoding (gateReplySortedScanInput (gateReplyRenderPrepare render)).1).length ≤
      4 * V + 8 := by
    change (encPair encNat (encPair pendingGateEncoding encNat) (layer, (0, 0, 0, none, []), 0)).length ≤ _
    rw [length_encPair]
    have hconst : ((encPair pendingGateEncoding encNat) ((0, 0, 0, none, []), 0)).length ≤ 20 := by decide
    dsimp only
    unfold V
    omega
  have hr := renderGateRepliesBudget_le d e f g render V (hl.trans hW) (hwidth.trans hW) hs
    (fun gate hm => (hg gate hm).trans hW)
    (fun gate hm => ((length_encNat_mono (by omega)).trans (hk gate hm)).trans (hwidth.trans hW))
    (fun r hm => (gateReplyReturned_width width layer live gs hn hc hw hk r hm).trans
      (by unfold V; omega))
  have hrlen : render.2.2.2.length = 2 * gs.length :=
    indexedGateLayerRenderInput_reply_length width layer live gs hn hc hw
  have hr' : gateReplyRenderPrepareBudget d e render +
      gateReplyRenderBudget f g (gateReplyRenderPrepare render) ≤ 90 * M := by
    rw [show 90 * M = 30 * (3 * N * B ^ D) by unfold M; ring]
    apply hr.trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul
    · rw [hrlen]
      change gs.length + 2 * gs.length + 1 ≤ _
      unfold N
      omega
    · exact hpow _ _ le_rfl ((le_max_right J R).trans (le_max_right P _))
  change indexedGateLayerBudget a b c d e f g p ≤
    200 * (N * (112 * W + 213) ^ D)
  rw [show 112 * W + 213 = B by unfold B V; omega]
  change (indexedGateLayerEncoding p).length + indexedGateLayerJoinBudget c p +
    depthRouteFetchBudget a b q + gateReplyRenderPrepareBudget d e render +
    gateReplyRenderBudget f g (gateReplyRenderPrepare render) ≤ 200 * M
  omega

end PCP.BGHSV05
