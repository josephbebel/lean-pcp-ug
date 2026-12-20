import PCP.BGHSV05.EccStar.Program.FrontierDepthSort

/-! Preserve the requesting gate address through the depth-lookup pass. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev DepthRouteEntry := DepthFetchEntry × ℕ
abbrev depthRouteEntryEncoding := encPair depthFetchEntryEncoding encNat
abbrev depthRouteResultEncoding := encPair encNat encNat

def depthRouteNext (p : DepthFetchState × DepthRouteEntry) : DepthFetchState :=
  depthFetchNext (p.1, p.2.1)

def depthRouteEmit (p : DepthFetchState × DepthRouteEntry) : List (ℕ × ℕ) :=
  (depthFetchEmit (p.1, p.2.1)).map fun depth => (p.2.2, depth)

def depthRoute : DepthFetchState → List DepthRouteEntry → List (ℕ × ℕ)
  | _, [] => []
  | state, entry :: rest => depthRouteEmit (state, entry) ++ depthRoute (depthRouteNext (state, entry)) rest

theorem depthRoute_map_depth (state : DepthFetchState) (entries : List DepthRouteEntry) :
    (depthRoute state entries).map Prod.snd = depthFetch state (entries.map Prod.fst) := by
  induction entries generalizing state with
  | nil => rfl
  | cons entry rest ih =>
    simp only [depthRoute, List.map_append, depthRouteEmit, List.map_map,
      List.map_cons, depthFetch, depthRouteNext, ih]
    change (depthFetchEmit (state, entry.1)).map id ++ _ = _
    rw [List.map_id]

theorem depthRoute_map_destination (state : DepthFetchState) (entries : List DepthRouteEntry) :
    (depthRoute state entries).map Prod.fst =
      entries.filterMap (fun e => if e.1.2.isSome then none else some e.2) := by
  induction entries generalizing state with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨⟨a, _ | depth⟩, dest⟩ <;>
      simp [depthRoute, depthRouteEmit, depthFetchEmit, ih]

/-- The routed pass pairs each correct depth with the destination stored in that request. -/
theorem depthRoute_eq_filterMap (value : ℕ → ℕ) (state : DepthFetchState) (entries : List DepthRouteEntry)
    (hfetch : depthFetch state (entries.map Prod.fst) =
      (entries.map Prod.fst).filterMap (fun e => if e.2.isSome then none else some (value e.1))) :
    depthRoute state entries = entries.filterMap
      (fun e => if e.1.2.isSome then none else some (e.2, value e.1.1)) := by
  let result := entries.filterMap (fun e => if e.1.2.isSome then none else some (e.2, value e.1.1))
  have hfst : result.map Prod.fst = (depthRoute state entries).map Prod.fst := by
    rw [depthRoute_map_destination]
    simp only [result, List.map_filterMap]
    apply List.filterMap_congr rfl
    intro e _
    rcases e with ⟨⟨a, _ | d⟩, dest⟩ <;> rfl
  have hsnd : result.map Prod.snd = (depthRoute state entries).map Prod.snd := by
    rw [depthRoute_map_depth, hfetch]
    simp only [result, List.map_filterMap, List.filterMap_map]
    apply List.filterMap_congr rfl
    intro e _
    rcases e with ⟨⟨a, _ | d⟩, dest⟩ <;> rfl
  exact (List.zip_of_prod (xs := depthRoute state entries) rfl rfl).trans
    (List.zip_of_prod hfst hsnd).symm

theorem depthRoute_stream (state : DepthFetchState) (entries : List DepthRouteEntry) :
    encList depthRouteResultEncoding (depthRoute state entries) = streamEmit depthRouteNext
      (fun p => encList depthRouteResultEncoding (depthRouteEmit p)) state entries := by
  induction entries generalizing state with
  | nil => rfl
  | cons entry rest ih => rw [depthRoute, encList_append, streamEmit, ih]

abbrev depthRouteRoundEncoding := encPair depthFetchStateEncoding depthRouteEntryEncoding

theorem computableInPolyTime_depthRouteNext :
    ComputableInPolyTime depthRouteNext depthRouteRoundEncoding depthFetchStateEncoding := by
  open ComputableInPolyTime in
  have hs := fst depthFetchStateEncoding depthRouteEntryEncoding
  have he := snd depthFetchStateEncoding depthRouteEntryEncoding
  exact computableInPolyTime_depthFetchNext.comp (hs.prod he.fst')

theorem computableInPolyTime_depthRouteEmit :
    ComputableInPolyTime depthRouteEmit depthRouteRoundEncoding (encList depthRouteResultEncoding) := by
  open ComputableInPolyTime in
  have hs := fst depthFetchStateEncoding depthRouteEntryEncoding
  have he := snd depthFetchStateEncoding depthRouteEntryEncoding
  have h := computableInPolyTime_depthFetchEmit.comp (hs.prod he.fst')
  have hmap : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.map (fun d => (p.1, d)))
      (encPair encNat (encList encNat)) (encList depthRouteResultEncoding) := by
    exact mapWith (f := fun q : ℕ × ℕ => q)
      (ComputableInDegree.id' (enc := depthRouteResultEncoding)).computableInPolyTime
      (fst encNat (encList encNat)) (snd encNat (encList encNat))
  exact hmap.comp (he.snd'.prod h)

abbrev DepthRouteInput := DepthFetchState × List DepthRouteEntry
abbrev depthRouteInputEncoding := encPair depthFetchStateEncoding (encList depthRouteEntryEncoding)

def depthRouteWidth (x : DepthRouteInput) : ℕ :=
  (depthFetchStateEncoding x.1).length + listMax (fun e => (depthRouteEntryEncoding e).length) x.2

theorem depthRouteEntry_projection_length (e : DepthRouteEntry) :
    (depthFetchEntryEncoding e.1).length ≤ (depthRouteEntryEncoding e).length := by
  rw [show (depthRouteEntryEncoding e).length =
    2 * (depthFetchEntryEncoding e.1).length + 1 + (encNat e.2).length from length_encPair e]
  omega

theorem depthRouteState_length (x : DepthRouteInput) (j : ℕ) (hj : j ≤ x.2.length) :
    (depthFetchStateEncoding (streamState x.1 depthRouteNext x.2 j)).length ≤ depthRouteWidth x := by
  induction j with
  | zero => exact Nat.le_add_right _ _
  | succ j ih =>
    have hj' : j < x.2.length := hj
    rw [streamState_succ _ _ _ hj']
    unfold depthRouteNext depthFetchNext
    split
    · exact (depthFetchLoad_length _).trans ((depthRouteEntry_projection_length x.2[j]).trans
        ((le_listMax (f := fun e => (depthRouteEntryEncoding e).length)
          (List.getElem_mem hj')).trans (Nat.le_add_left _ _)))
    · exact ih (Nat.le_of_succ_le hj)

/-- Run the lookup on a sorted stream and emit each depth with its destination. -/
theorem computableInTimeAndSpace_depthRoute :
    ∃ c d : ℕ, ComputableInTimeAndSpace (fun x : DepthRouteInput => depthRoute x.1 x.2)
      depthRouteInputEncoding (encList depthRouteResultEncoding)
      (fun x => c * ((depthRouteInputEncoding x).length +
        (x.2.length + 1) * (depthRouteWidth x + 1) ^ d + 1))
      (fun x => c * ((depthRouteWidth x + 1) ^ d + 1)) := by
  exact ComputableInTimeAndSpace.streamFold_pair_list (encIn := depthRouteInputEncoding)
    Prod.fst Prod.snd (fun _ => rfl) computableInPolyTime_depthRouteNext computableInPolyTime_depthRouteEmit
    (g := fun x => depthRoute x.1 x.2) (fun x => depthRoute_stream x.1 x.2)
    (lMax := depthRouteWidth) depthRouteState_length
    (fun x _ hj => (le_listMax (f := fun e => (depthRouteEntryEncoding e).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))

end PCP.BGHSV05
