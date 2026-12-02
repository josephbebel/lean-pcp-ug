import PCP.BGHSV05.EccStar.Program.FrontierDepthLoop

/-! Annotate live addresses with their positions in the gate vector. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman EccStarProgramMachine

def livePositionNext (p : ℕ × α) : ℕ := p.1 + 1
def livePositionEmit (p : ℕ × α) : List (α × ℕ) := [(p.2, p.1)]

theorem livePosition_zipIdx_eq_map (addresses : List ℕ) (h : addresses.Nodup) (start : ℕ) :
    addresses.zipIdx start = addresses.map (fun a => (a, start + addresses.idxOf a)) := by
  induction addresses generalizing start with
  | nil => rfl
  | cons a addresses ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    rw [List.zipIdx_cons, ih ht, List.map_cons, List.idxOf_cons_self, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro b hb
    have hab : a ≠ b := fun he => ha (he.symm ▸ hb)
    rw [List.idxOf_cons_ne _ hab]
    congr 1
    omega

theorem livePosition_natSweepList (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    (natSweepList C (d + 1)).zipIdx 0 =
      (natSweepList C (d + 1)).map (fun a => (a, natLivePos C (d + 1) a)) := by
  simpa only [Nat.zero_add, natLivePos] using
    (livePosition_zipIdx_eq_map (natSweepList C (d + 1)) (nodup_natSweepList C d) 0)

abbrev indexedPositionRequestsEncoding :=
  encPair encNat (encPair (encList depthRouteResultEncoding) (encList depthRouteResultEncoding))

def indexedPositionRequests (p : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    ℕ × List DepthRouteEntry :=
  (p.1, p.2.1.map depthRoundStored ++ p.2.2.map (fun e => depthRoundRequest (e.2, e.1)))

/-- Use the same address join as the depth pass, with live positions as the stored values. -/
def livePositionRequests (width : ℕ) (live requests : List ℕ) : ℕ × List DepthRouteEntry :=
  indexedPositionRequests (width, live.zipIdx 0, requests.zipIdx 0)

theorem computableInO_indexedPositionRequests :
    ComputableInO indexedPositionRequests indexedPositionRequestsEncoding
      (encPair encNat (encList depthRouteEntryEncoding))
      (fun p => (indexedPositionRequestsEncoding p).length)
      (fun p => (indexedPositionRequestsEncoding p).length) := by
  let R := depthRouteResultEncoding
  let E := encList R
  let H := encPair E E
  have ha := ComputableInO.fst encNat encNat
  have hb := ComputableInO.snd encNat encNat
  have hs : ComputableInO depthRoundStored R depthRouteEntryEncoding
      (fun p => (R p).length) (fun p => (R p).length) := by
    have h := (ha.prod (ComputableInO.some'.comp_linear hb)).prod
      (ComputableInO.const (encMid := encNat) 0)
    exact h.mono 3 (fun _ => by simp only [R, depthRouteResultEncoding]; omega)
      (fun _ => by simp only [R, depthRouteResultEncoding]; omega)
  have hr : ComputableInO (fun p : ℕ × ℕ => depthRoundRequest (p.2, p.1))
      R depthRouteEntryEncoding (fun p => (R p).length) (fun p => (R p).length) := by
    have h := (ha.prod (ComputableInO.const (encMid := encOption encNat) none)).prod hb
    exact h.mono 3 (fun _ => by simp only [R, depthRouteResultEncoding]; omega)
      (fun _ => by simp only [R, depthRouteResultEncoding]; omega)
  have hw := ComputableInO.fst encNat H
  have hp := ComputableInO.snd encNat H
  have hleft := (computableInO_mapRecords_linear hs).comp_linear hp.fst'
  have hright := (computableInO_mapRecords_linear hr).comp_linear hp.snd'
  exact (hw.prod (hleft.listAppend' hright)).mono 3
    (fun _ => by simp only [indexedPositionRequestsEncoding, H, E, R, depthRouteResultEncoding]; omega)
    (fun _ => by simp only [indexedPositionRequestsEncoding, H, E, R, depthRouteResultEncoding]; omega)

theorem computableInO_livePositionReplyValues :
    ComputableInO (List.map (Prod.snd : ℕ × ℕ → ℕ))
      (encList depthRouteResultEncoding) (encList encNat)
      (fun xs => (encList depthRouteResultEncoding xs).length)
      (fun xs => (encList depthRouteResultEncoding xs).length) :=
  computableInO_mapRecords_linear (ComputableInO.snd encNat encNat)

def indexedPositionReplies (p : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : List ℕ :=
  (depthRouteReturned (indexedPositionRequests p)).map Prod.snd

def indexedPositionReplyBudget (a b c : ℕ) (p : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : ℕ :=
  let req := indexedPositionRequests p
  (indexedPositionRequestsEncoding p).length + depthRouteReturnedBudget a b c req +
    (encList depthRouteResultEncoding (depthRouteReturned req)).length

theorem computableInO_indexedPositionReplies :
    ∃ a b c : ℕ, ComputableInO indexedPositionReplies indexedPositionRequestsEncoding
      (encList encNat) (indexedPositionReplyBudget a b c) (indexedPositionReplyBudget a b c) := by
  obtain ⟨a, b, c, hj⟩ := computableInO_depthRouteReturned
  have h := (computableInO_livePositionReplyValues.comp' hj).comp' computableInO_indexedPositionRequests
  refine ⟨a, b, c, h.mono 1 (fun p => ?_) (fun p => ?_)⟩
  all_goals simp only [indexedPositionReplyBudget]; omega

theorem livePositionRequestSources (requests : List ℕ) (start : ℕ) :
    (requests.zipIdx start).map (fun e => (depthRoundRequest (e.2, e.1)).1) =
      requests.map (fun a => (a, none)) := by
  induction requests generalizing start with
  | nil => rfl
  | cons a tail ih =>
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, ← ih (start + 1)]
    rfl

def depthValueRequests (width : ℕ) (table : List (ℕ × ℕ)) (requests : List ℕ) :
    ℕ × List DepthRouteEntry :=
  indexedPositionRequests (width, table, requests.zipIdx 0)

theorem depthValueRequests_returned_perm (width : ℕ) (live requests : List ℕ) (value : ℕ → ℕ)
    (hc : ∀ a ∈ requests, a ∈ live)
    (hw : ∀ e ∈ (depthValueRequests width (live.map (fun a => (a, value a))) requests).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width) :
    (depthRouteReturned (depthValueRequests width (live.map (fun a => (a, value a))) requests)).Perm
      ((requests.zipIdx 0).map fun e => (e.2, value e.1)) := by
  let p := depthValueRequests width (live.map (fun a => (a, value a))) requests
  have hstored : (live.map (fun a => (a, value a))).map (fun e => (depthRoundStored e).1) =
      live.map (fun a => (a, some (value a))) := by
    simp [List.map_map, Function.comp_def, depthRoundStored]
  have hrequest := livePositionRequestSources requests 0
  have hentries : p.2.map Prod.fst =
      live.map (fun a => (a, some (value a))) ++ requests.map (fun a => (a, none)) := by
    simp only [p, depthValueRequests, indexedPositionRequests, List.map_append]
    simp only [List.map_map, Function.comp_def] at hstored ⊢
    rw [hstored, hrequest]
  have hval : ∀ a d, (a, some d) ∈ p.2.map Prod.fst → d = value a := by
    intro a d h
    rw [hentries, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp h
      cases hb
      rfl
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp h
      cases hb
  have hcover : ∀ a, (a, none) ∈ p.2.map Prod.fst →
      (a, some (value a)) ∈ p.2.map Prod.fst := by
    intro a h
    rw [hentries, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp h
      cases hb
    · obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      cases he
      exact Or.inl (List.mem_map.mpr ⟨a, hc a hb, rfl⟩)
  have h := (depthReturnSorted_perm (depthRouteReturnedInput p)).trans
    (depthRouteReturnedInput_perm value p hw hval hcover)
  simpa [p, depthRouteReturned, depthValueRequests, indexedPositionRequests, depthRoundStored, depthRoundRequest,
    List.filterMap_append, List.filterMap_map, Function.comp_def] using h

theorem depthValueReplies_order (value : ℕ → ℕ) (requests : List ℕ) (start : ℕ) :
    ((requests.zipIdx start).map fun e => (e.2, value e.1)).Pairwise
      (fun a b => a.1 ≤ b.1) := by
  induction requests generalizing start with
  | nil => exact List.Pairwise.nil
  | cons a tail ih =>
    rw [List.zipIdx_cons, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih (start + 1)⟩
    intro e he
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (Nat.le_succ _) (List.le_snd_of_mem_zipIdx hentry)

theorem depthValueRequests_returned_eq (width : ℕ) (live requests : List ℕ) (value : ℕ → ℕ)
    (hc : ∀ a ∈ requests, a ∈ live)
    (hw : ∀ e ∈ (depthValueRequests width (live.map (fun a => (a, value a))) requests).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hindex : ∀ i < requests.length, (encNat i).length ≤ width) :
    depthRouteReturned (depthValueRequests width (live.map (fun a => (a, value a))) requests) =
      (requests.zipIdx 0).map fun e => (e.2, value e.1) := by
  let p := depthValueRequests width (live.map (fun a => (a, value a))) requests
  let replies := (requests.zipIdx 0).map fun e => (e.2, value e.1)
  have hp : (depthRouteReturned p).Perm replies := depthValueRequests_returned_perm width live requests value hc hw
  have hunique : ∀ a ∈ replies, ∀ b ∈ replies, a.1 = b.1 → a = b := by
    intro a ha b hb h
    obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨y, j⟩, hy, rfl⟩ := List.mem_map.mp hb
    change i = j at h
    subst j
    rw [List.mk_mem_zipIdx_iff_getElem?] at hx hy
    rw [hx] at hy
    cases hy
    rfl
  have hsorted : (depthRouteReturned p).Pairwise (fun a b => a.1 ≤ b.1) := by
    apply depthReturnSorted_order
    intro e he
    have he' : e ∈ depthRouteReturned p := (depthReturnSorted_perm _).mem_iff.mpr he
    obtain ⟨⟨a, i⟩, hi, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp he')
    exact hindex i (List.mem_zipIdx' hi).1
  apply List.Perm.eq_of_pairwise _ hsorted (depthValueReplies_order value requests 0) hp
  intro a b ha hb hab hba
  exact hunique a (hp.mem_iff.mp ha) b hb (Nat.le_antisymm hab hba)

theorem livePositionRequests_returned_perm (width : ℕ) (live requests : List ℕ)
    (hn : live.Nodup) (hc : ∀ a ∈ requests, a ∈ live)
    (hw : ∀ e ∈ (livePositionRequests width live requests).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width) :
    (depthRouteReturned (livePositionRequests width live requests)).Perm
      ((requests.zipIdx 0).map fun e => (e.2, live.idxOf e.1)) := by
  unfold livePositionRequests at hw ⊢
  rw [livePosition_zipIdx_eq_map live hn 0] at hw ⊢
  simp only [Nat.zero_add] at hw ⊢
  exact depthValueRequests_returned_perm width live requests live.idxOf hc hw

theorem livePositionRequests_returned_eq (width : ℕ) (live requests : List ℕ)
    (hn : live.Nodup) (hc : ∀ a ∈ requests, a ∈ live)
    (hw : ∀ e ∈ (livePositionRequests width live requests).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hindex : ∀ i < requests.length, (encNat i).length ≤ width) :
    depthRouteReturned (livePositionRequests width live requests) =
      (requests.zipIdx 0).map fun e => (e.2, live.idxOf e.1) := by
  unfold livePositionRequests at hw ⊢
  rw [livePosition_zipIdx_eq_map live hn 0] at hw ⊢
  simp only [Nat.zero_add] at hw ⊢
  exact depthValueRequests_returned_eq width live requests live.idxOf hc hw hindex

theorem livePosition_stream (enc : α ↪ List Bool) (start : ℕ) (addresses : List α) :
    encList (encPair enc encNat) (addresses.zipIdx start) =
      streamEmit livePositionNext (fun p => encList (encPair enc encNat) (livePositionEmit p)) start addresses := by
  induction addresses generalizing start with
  | nil => rfl
  | cons a addresses ih =>
    rw [List.zipIdx_cons, streamEmit, livePositionNext, livePositionEmit, ← ih]
    simp only [encList_cons, encList_nil, List.append_nil]

theorem livePosition_streamState (start : ℕ) (addresses : List α) (j : ℕ) (hj : j ≤ addresses.length) :
    streamState start livePositionNext addresses j = start + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [streamState_succ _ _ _ hj]
    simp only [livePositionNext, ih (Nat.le_of_succ_le hj), Nat.add_assoc]

abbrev binaryIndexEncoding (enc : α ↪ List Bool) := encPair encNat (encList enc)
abbrev livePositionEncoding := binaryIndexEncoding encNat

def binaryIndexWidth (enc : α ↪ List Bool) (x : ℕ × List α) : ℕ :=
  (encNat (x.1 + x.2.length)).length + listMax (fun a => (enc a).length) x.2

/-- Enumerate positions on a single scan with a binary counter. -/
theorem computableInTimeAndSpace_binaryIndex {α : Type} (enc : α ↪ List Bool) :
    ∃ c d : ℕ, ComputableInTimeAndSpace (fun x : ℕ × List α => x.2.zipIdx x.1)
      (binaryIndexEncoding enc) (encList (encPair enc encNat))
      (fun x => c * ((binaryIndexEncoding enc x).length +
        (x.2.length + 1) * (binaryIndexWidth enc x + 1) ^ d + 1))
      (fun x => c * ((binaryIndexWidth enc x + 1) ^ d + 1)) := by
  have hi := ComputableInPolyTime.fst encNat enc
  have ha := ComputableInPolyTime.snd encNat enc
  have hn : ComputableInPolyTime livePositionNext (encPair encNat enc) encNat :=
    ComputableInPolyTime.binary_add' hi (ComputableInPolyTime.const 1)
  have hsingle : ComputableInDegree (fun p : α × ℕ => [p]) (encPair enc encNat)
      (encList (encPair enc encNat)) 1 1 :=
    .of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil]
  have he : ComputableInPolyTime livePositionEmit (encPair encNat enc) (encList (encPair enc encNat)) :=
    hsingle.computableInPolyTime.comp (ha.prod hi)
  exact ComputableInTimeAndSpace.streamFold_pair_list (encIn := binaryIndexEncoding enc)
    Prod.fst Prod.snd (fun _ => rfl) hn he (g := fun x => x.2.zipIdx x.1)
    (fun x => livePosition_stream enc x.1 x.2) (lMax := binaryIndexWidth enc)
    (fun x j hj => by
      rw [livePosition_streamState _ _ _ hj]
      exact (length_encNat_mono (Nat.add_le_add_left hj _)).trans (Nat.le_add_right _ _))
    (fun _ _ hj => (le_listMax (f := fun a => (enc a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))

abbrev PositionBatch := ℕ × List ℕ × List ℕ
abbrev positionBatchEncoding := encPair encNat (encPair (encList encNat) (encList encNat))

def positionBatchIndex (p : PositionBatch) : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (p.1, p.2.1.zipIdx 0, p.2.2.zipIdx 0)

def binaryIndexBudget (enc : α ↪ List Bool) (d : ℕ) (p : ℕ × List α) : ℕ :=
  (binaryIndexEncoding enc p).length + (p.2.length + 1) * (binaryIndexWidth enc p + 1) ^ d + 1

abbrev livePositionScanBudget := binaryIndexBudget encNat

theorem computableInO_binaryIndex {α : Type} (enc : α ↪ List Bool) :
    ∃ d : ℕ, ComputableInO (fun p : ℕ × List α => p.2.zipIdx p.1) (binaryIndexEncoding enc)
      (encList (encPair enc encNat)) (binaryIndexBudget enc d) (binaryIndexBudget enc d) := by
  obtain ⟨c, d, h⟩ := computableInTimeAndSpace_binaryIndex enc
  refine ⟨d, ComputableInO.of_bounds h c (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)) ?_ ?_⟩
  · intro p
    apply Nat.mul_le_mul_left
    have hm := Nat.le_mul_of_pos_left ((binaryIndexWidth enc p + 1) ^ d) (Nat.succ_pos p.2.length)
    rw [Nat.succ_eq_add_one] at hm
    unfold binaryIndexBudget
    omega
  · exact fun p => (h.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

def positionBatchIndexBudget (d : ℕ) (p : PositionBatch) : ℕ :=
  (positionBatchEncoding p).length +
    ((positionBatchEncoding p).length + livePositionScanBudget d (0, p.2.1)) +
    ((positionBatchEncoding p).length + livePositionScanBudget d (0, p.2.2))

theorem computableInO_positionBatchIndex :
    ∃ d : ℕ, ComputableInO positionBatchIndex positionBatchEncoding indexedPositionRequestsEncoding
      (positionBatchIndexBudget d) (positionBatchIndexBudget d) := by
  obtain ⟨d, hs⟩ := computableInO_binaryIndex encNat
  let L := encList encNat
  let H := encPair L L
  have hw := ComputableInO.fst encNat H
  have hr := ComputableInO.snd encNat H
  have hz := ComputableInO.const (encIn := positionBatchEncoding) (encMid := encNat) 0
  have hl := hs.comp' (hz.prod hr.fst')
  have hh := hs.comp' (hz.prod hr.snd')
  refine ⟨d, (hw.prod (hl.prod hh)).mono 3 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals
    simp only [positionBatchIndexBudget, positionBatchEncoding, livePositionScanBudget, H, L]
    omega

def positionBatchReplies (p : PositionBatch) : List ℕ :=
  indexedPositionReplies (positionBatchIndex p)

theorem computableInO_positionBatchReplies :
    ∃ a b c d : ℕ, ComputableInO positionBatchReplies positionBatchEncoding (encList encNat)
      (fun p => positionBatchIndexBudget d p + indexedPositionReplyBudget a b c (positionBatchIndex p))
      (fun p => positionBatchIndexBudget d p + indexedPositionReplyBudget a b c (positionBatchIndex p)) := by
  obtain ⟨d, hi⟩ := computableInO_positionBatchIndex
  obtain ⟨a, b, c, hr⟩ := computableInO_indexedPositionReplies
  exact ⟨a, b, c, d, hr.comp' hi⟩

end PCP.BGHSV05
