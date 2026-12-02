import PCP.BGHSV05.EccStar.Program.FrontierDepthRoute

/-! Sort argument lookups by source address, then route depths to their destination gates. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def depthRouteRadixRecord (e : DepthRouteEntry) : RadixRecord DepthRouteEntry :=
  (encNat (depthFetchKey e.1), e)

def depthRouteRadixInput (p : ℕ × List DepthRouteEntry) : ℕ × List (RadixRecord DepthRouteEntry) :=
  (p.1, p.2.map depthRouteRadixRecord)

def depthRouteSorted (p : ℕ × List DepthRouteEntry) : List DepthRouteEntry :=
  (frontierRadixSort (depthRouteRadixInput p)).map Prod.snd

theorem depthRouteSorted_perm (p : ℕ × List DepthRouteEntry) : (depthRouteSorted p).Perm p.2 := by
  have h := (frontierRadixStep_perm (0, (depthRouteRadixInput p).2) p.1).map
    (Prod.snd : RadixRecord DepthRouteEntry → DepthRouteEntry)
  simpa [depthRouteSorted, depthRouteRadixInput, depthRouteRadixRecord, frontierRadixSort,
    List.map_map, Function.comp_def] using h

theorem depthRouteSorted_map (p : ℕ × List DepthRouteEntry) :
    (depthRouteSorted p).map Prod.fst = sortDepthFetchEntries (p.1, p.2.map Prod.fst) := by
  unfold depthRouteSorted sortDepthFetchEntries depthRouteRadixInput depthFetchRadixInput
  rw [frontierRadixSort_stable, frontierRadixSort_stable, List.map_flatMap, List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  induction p.2 with
  | nil => rfl
  | cons e tail ih =>
    by_cases h : frontierRadixKey (encNat (depthFetchKey e.1)) p.1 = j <;>
      simp only [List.map_cons, List.filter_cons, depthRouteRadixRecord,
        depthFetchRadixRecord, beq_iff_eq, h, ite_true, ite_false, ih]

abbrev depthRouteSortEncoding := encPair encNat (encList depthRouteEntryEncoding)

theorem computableInO_depthRouteRadixRecord :
    ComputableInO depthRouteRadixRecord depthRouteEntryEncoding (frontierRadixRecordEncoding depthRouteEntryEncoding)
      (fun e => (depthRouteEntryEncoding e).length) (fun e => (depthRouteEntryEncoding e).length) := by
  have hkey := (ComputableInO.fst encBits depthFetchEntryEncoding).comp_linear
    computableInO_depthFetchRadixRecord
  have h := (hkey.comp_linear (ComputableInO.fst depthFetchEntryEncoding encNat)).prod
    (ComputableInO.id' (encMid := depthRouteEntryEncoding))
  exact h.mono 2 (fun _ => by unfold depthRouteEntryEncoding; omega)
    (fun _ => by unfold depthRouteEntryEncoding; omega)

theorem computableInO_depthRouteRadixInput :
    ComputableInO depthRouteRadixInput depthRouteSortEncoding (frontierRadixInputEncoding depthRouteEntryEncoding)
      (fun p => (depthRouteSortEncoding p).length) (fun p => (depthRouteSortEncoding p).length) := by
  let E := encList depthRouteEntryEncoding
  have h := (ComputableInO.fst encNat E).prod
    ((computableInO_mapRecords_linear computableInO_depthRouteRadixRecord).comp_linear (ComputableInO.snd encNat E))
  exact h.mono 2 (fun _ => by unfold depthRouteSortEncoding E; omega)
    (fun _ => by unfold depthRouteSortEncoding E; omega)

theorem computableInO_depthRouteSorted :
    ∃ d : ℕ, ComputableInO depthRouteSorted depthRouteSortEncoding (encList depthRouteEntryEncoding)
      (fun p => (depthRouteSortEncoding p).length +
        frontierRadixSortBudget depthRouteEntryEncoding d (depthRouteRadixInput p))
      (fun p => (depthRouteSortEncoding p).length +
        frontierRadixSortBudget depthRouteEntryEncoding d (depthRouteRadixInput p)) := by
  obtain ⟨d, hsort⟩ := computableInO_frontierRadixSort depthRouteEntryEncoding
  have hproj := computableInO_mapRecords_linear (ComputableInO.snd encBits depthRouteEntryEncoding)
  exact ⟨d, (hproj.comp_linear hsort).comp' computableInO_depthRouteRadixInput⟩

def depthReturnRadixRecord (e : ℕ × ℕ) : RadixRecord (ℕ × ℕ) := (encNat e.1, e)

def depthReturnRadixInput (p : ℕ × List (ℕ × ℕ)) : ℕ × List (RadixRecord (ℕ × ℕ)) :=
  (p.1, p.2.map depthReturnRadixRecord)

def depthReturnSorted (p : ℕ × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (frontierRadixSort (depthReturnRadixInput p)).map Prod.snd

theorem depthReturnSorted_perm (p : ℕ × List (ℕ × ℕ)) : (depthReturnSorted p).Perm p.2 := by
  have h := (frontierRadixStep_perm (0, (depthReturnRadixInput p).2) p.1).map
    (Prod.snd : RadixRecord (ℕ × ℕ) → ℕ × ℕ)
  simpa [depthReturnSorted, depthReturnRadixInput, depthReturnRadixRecord, frontierRadixSort,
    List.map_map, Function.comp_def] using h

theorem depthReturnSorted_map (p : ℕ × List (ℕ × ℕ)) :
    (depthReturnSorted p).map Prod.fst = radixLiveAddresses (p.1, p.2.map Prod.fst) := by
  unfold depthReturnSorted radixLiveAddresses depthReturnRadixInput radixLiveInput
  rw [frontierRadixSort_stable, frontierRadixSort_stable, List.map_flatMap, List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  induction p.2 with
  | nil => rfl
  | cons e tail ih =>
    by_cases h : frontierRadixKey (encNat e.1) p.1 = j <;>
      simp only [List.map_cons, List.filter_cons, depthReturnRadixRecord,
        radixLiveAddress, beq_iff_eq, h, ite_true, ite_false, ih]

theorem depthReturnSorted_order (p : ℕ × List (ℕ × ℕ))
    (hw : ∀ e ∈ p.2, (encNat e.1).length ≤ p.1) :
    (depthReturnSorted p).Pairwise fun a b => a.1 ≤ b.1 := by
  rw [← List.pairwise_map, depthReturnSorted_map]
  apply radixLiveAddresses_sorted
  intro n hn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  exact hw _ he

abbrev depthReturnSortEncoding := encPair encNat (encList depthRouteResultEncoding)

theorem computableInO_depthReturnRadixInput :
    ComputableInO depthReturnRadixInput depthReturnSortEncoding
      (frontierRadixInputEncoding depthRouteResultEncoding)
      (fun p => (depthReturnSortEncoding p).length) (fun p => (depthReturnSortEncoding p).length) := by
  let E := depthRouteResultEncoding
  let L := encList E
  have hbits : ComputableInDegree (fun n => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have htag : ComputableInO depthReturnRadixRecord E (frontierRadixRecordEncoding E)
      (fun p => (E p).length) (fun p => (E p).length) := by
    have h := (hbits.inO_one.comp_linear (ComputableInO.fst encNat encNat)).prod
      (ComputableInO.id' (encMid := E))
    exact h.mono 2 (fun _ => by unfold E depthRouteResultEncoding; omega)
      (fun _ => by unfold E depthRouteResultEncoding; omega)
  have h := (ComputableInO.fst encNat L).prod
    ((computableInO_mapRecords_linear htag).comp_linear (ComputableInO.snd encNat L))
  exact h.mono 2 (fun _ => by simp only [depthReturnSortEncoding, E, L]; omega)
    (fun _ => by simp only [depthReturnSortEncoding, E, L]; omega)

theorem computableInO_depthReturnSorted :
    ∃ d : ℕ, ComputableInO depthReturnSorted depthReturnSortEncoding (encList depthRouteResultEncoding)
      (fun p => (depthReturnSortEncoding p).length +
        frontierRadixSortBudget depthRouteResultEncoding d (depthReturnRadixInput p))
      (fun p => (depthReturnSortEncoding p).length +
        frontierRadixSortBudget depthRouteResultEncoding d (depthReturnRadixInput p)) := by
  obtain ⟨d, hsort⟩ := computableInO_frontierRadixSort depthRouteResultEncoding
  have hproj := computableInO_mapRecords_linear (ComputableInO.snd encBits depthRouteResultEncoding)
  exact ⟨d, (hproj.comp_linear hsort).comp' computableInO_depthReturnRadixInput⟩

def depthRouteSortedInput (p : ℕ × List DepthRouteEntry) : DepthRouteInput :=
  (none, depthRouteSorted p)

def depthRouteReturnedInput (p : ℕ × List DepthRouteEntry) : ℕ × List (ℕ × ℕ) :=
  (p.1, depthRoute none (depthRouteSorted p))

def depthRouteReturned (p : ℕ × List DepthRouteEntry) : List (ℕ × ℕ) :=
  depthReturnSorted (depthRouteReturnedInput p)

theorem depthRouteReturnedInput_perm (value : ℕ → ℕ) (p : ℕ × List DepthRouteEntry)
    (hw : ∀ e ∈ p.2.map Prod.fst, (encNat (depthFetchKey e)).length ≤ p.1)
    (hvalues : ∀ a d, (a, some d) ∈ p.2.map Prod.fst → d = value a)
    (hcover : ∀ a, (a, none) ∈ p.2.map Prod.fst → (a, some (value a)) ∈ p.2.map Prod.fst) :
    (depthRouteReturnedInput p).2.Perm (p.2.filterMap
      (fun e => if e.1.2.isSome then none else some (e.2, value e.1.1))) := by
  have h := depthFetchSorted_eq_filterMap value (p.1, p.2.map Prod.fst) hw hvalues hcover
  change depthFetch none (sortDepthFetchEntries (p.1, p.2.map Prod.fst)) = _ at h
  rw [← depthRouteSorted_map] at h
  change (depthRoute none (depthRouteSorted p)).Perm _
  rw [depthRoute_eq_filterMap value none (depthRouteSorted p) h]
  exact (depthRouteSorted_perm p).filterMap _

theorem depthRouteReturned_perm (value : ℕ → ℕ) (p : ℕ × List DepthRouteEntry)
    (hw : ∀ e ∈ p.2.map Prod.fst, (encNat (depthFetchKey e)).length ≤ p.1)
    (hvalues : ∀ a d, (a, some d) ∈ p.2.map Prod.fst → d = value a)
    (hcover : ∀ a, (a, none) ∈ p.2.map Prod.fst → (a, some (value a)) ∈ p.2.map Prod.fst) :
    (depthRouteReturned p).Perm ((depthRouteSorted p).filterMap
      (fun e => if e.1.2.isSome then none else some (e.2, value e.1.1))) := by
  have h := depthFetchSorted_eq_filterMap value (p.1, p.2.map Prod.fst) hw hvalues hcover
  change depthFetch none (sortDepthFetchEntries (p.1, p.2.map Prod.fst)) = _ at h
  rw [← depthRouteSorted_map] at h
  have hr := depthRoute_eq_filterMap value none (depthRouteSorted p) h
  exact (depthReturnSorted_perm (depthRouteReturnedInput p)).trans (List.Perm.of_eq hr)

def depthRouteBudget (d : ℕ) (x : DepthRouteInput) : ℕ :=
  (depthRouteInputEncoding x).length + (x.2.length + 1) * (depthRouteWidth x + 1) ^ d + 1

def depthRouteFetchBudget (a b : ℕ) (p : ℕ × List DepthRouteEntry) : ℕ :=
  3 * (depthRouteSortEncoding p).length +
    frontierRadixSortBudget depthRouteEntryEncoding a (depthRouteRadixInput p) +
    depthRouteBudget b (depthRouteSortedInput p)

theorem computableInO_depthRouteReturnedInput :
    ∃ a b : ℕ, ComputableInO depthRouteReturnedInput depthRouteSortEncoding depthReturnSortEncoding
      (depthRouteFetchBudget a b) (depthRouteFetchBudget a b) := by
  obtain ⟨a, ha⟩ := computableInO_depthRouteSorted
  obtain ⟨k, b, hb⟩ := computableInTimeAndSpace_depthRoute
  have hr : ComputableInO (fun x : DepthRouteInput => depthRoute x.1 x.2)
      depthRouteInputEncoding (encList depthRouteResultEncoding) (depthRouteBudget b) (depthRouteBudget b) := by
    apply ComputableInO.of_bounds hb k
    · exact fun x => Nat.mul_le_mul_left _ (Nat.le_succ (depthRouteBudget b x))
    · intro x
      apply Nat.mul_le_mul_left
      have h := Nat.le_mul_of_pos_left ((depthRouteWidth x + 1) ^ b) (Nat.succ_pos x.2.length)
      rw [Nat.succ_eq_add_one] at h
      unfold depthRouteBudget
      omega
    · exact fun x => (hb.length_le x).trans (Nat.mul_le_mul_left _ (Nat.le_succ (depthRouteBudget b x)))
  have hp := (ComputableInO.const (encIn := depthRouteSortEncoding) (encMid := depthFetchStateEncoding) none).prod ha
  have h := (ComputableInO.fst encNat (encList depthRouteEntryEncoding)).prod (hr.comp' hp)
  refine ⟨a, b, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [depthRouteFetchBudget, depthRouteSortedInput,
      depthRouteSortEncoding, Nat.one_mul]
    omega

def depthRouteReturnedBudget (a b c : ℕ) (p : ℕ × List DepthRouteEntry) : ℕ :=
  let out := depthRouteReturnedInput p
  depthRouteFetchBudget a b p + ((depthReturnSortEncoding out).length +
    frontierRadixSortBudget depthRouteResultEncoding c (depthReturnRadixInput out))

/-- Run both radix passes and the destination-preserving fetch as one native machine. -/
theorem computableInO_depthRouteReturned :
    ∃ a b c : ℕ, ComputableInO depthRouteReturned depthRouteSortEncoding (encList depthRouteResultEncoding)
      (depthRouteReturnedBudget a b c) (depthRouteReturnedBudget a b c) := by
  obtain ⟨a, b, hf⟩ := computableInO_depthRouteReturnedInput
  obtain ⟨c, hc⟩ := computableInO_depthReturnSorted
  exact ⟨a, b, c, hc.comp' hf⟩

end PCP.BGHSV05
