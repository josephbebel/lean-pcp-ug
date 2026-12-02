import PCP.BGHSV05.EccStar.Program.FrontierDepthFetch
import PCP.BGHSV05.EccStar.Program.FrontierDedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition

/-! Put depth values before requests at the same address. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def depthFetchKey (entry : DepthFetchEntry) : ℕ :=
  entry.1 + entry.1 + (if entry.2.isSome then 0 else 1)

theorem depthFetchKey_value_lt_request (address depth : ℕ) :
    depthFetchKey (address, some depth) < depthFetchKey (address, none) := by
  simp [depthFetchKey]

theorem depthFetchKey_address_mono {a b : DepthFetchEntry} (h : depthFetchKey a ≤ depthFetchKey b) :
    a.1 ≤ b.1 := by
  obtain ⟨a, _ | da⟩ := a <;> obtain ⟨b, _ | db⟩ := b <;> simp [depthFetchKey] at h ⊢ <;> omega

theorem depthFetch_eq_filterMap (value : ℕ → ℕ) (state : DepthFetchState)
    (entries : List DepthFetchEntry)
    (hs : entries.Pairwise (fun a b => depthFetchKey a ≤ depthFetchKey b))
    (hstate : ∀ a d, state = some (a, d) → d = value a ∧ ∀ e ∈ entries, a ≤ e.1)
    (hvalues : ∀ a d, (a, some d) ∈ entries → d = value a)
    (hcover : ∀ a, (a, none) ∈ entries → state = some (a, value a) ∨ (a, some (value a)) ∈ entries) :
    depthFetch state entries = entries.filterMap (fun e => if e.2.isSome then none else some (value e.1)) := by
  induction entries generalizing state with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨a, _ | d⟩ := entry
    · have hhit : state = some (a, value a) := by
        rcases hcover a List.mem_cons_self with he | he
        · exact he
        · rcases List.mem_cons.mp he with he | he
          · cases he
          · have ho := (List.pairwise_cons.mp hs).1 _ he
            exact (Nat.not_lt_of_ge ho (depthFetchKey_value_lt_request a (value a))).elim
      have ht : depthFetch state rest = rest.filterMap (fun e => if e.2.isSome then none else some (value e.1)) := by
        apply ih state (List.pairwise_cons.mp hs).2
        · exact fun b v h => ⟨(hstate b v h).1, fun e he => (hstate b v h).2 e (List.mem_cons_of_mem _ he)⟩
        · exact fun b v h => hvalues b v (List.mem_cons_of_mem _ h)
        · intro b hb
          rcases hcover b (List.mem_cons_of_mem _ hb) with he | he
          · exact Or.inl he
          · rcases List.mem_cons.mp he with he | he
            · cases he
            · exact Or.inr he
      rw [depthFetch, List.filterMap_cons, ← ht]
      simp [depthFetchNext, depthFetchEmit, hhit]
    · have hd : d = value a := hvalues a d List.mem_cons_self
      have ht : depthFetch (some (a, d)) rest =
          rest.filterMap (fun e => if e.2.isSome then none else some (value e.1)) := by
        apply ih (some (a, d)) (List.pairwise_cons.mp hs).2
        · intro b v he
          cases he
          exact ⟨hd, fun e hm => depthFetchKey_address_mono ((List.pairwise_cons.mp hs).1 e hm)⟩
        · exact fun b v h => hvalues b v (List.mem_cons_of_mem _ h)
        · intro b hb
          rcases hcover b (List.mem_cons_of_mem _ hb) with he | he
          · have h₁ := (hstate b (value b) he).2 (a, some d) List.mem_cons_self
            have h₂ := depthFetchKey_address_mono ((List.pairwise_cons.mp hs).1 (b, none) hb)
            have hab : a = b := Nat.le_antisymm h₂ h₁
            exact Or.inl (by subst b; rw [hd])
          · rcases List.mem_cons.mp he with he | he
            · exact Or.inl (congrArg some (by simpa using he.symm))
            · exact Or.inr he
      simpa [depthFetch, depthFetchNext, depthFetchEmit, depthFetchLoad] using ht

def depthFetchRadixRecord (entry : DepthFetchEntry) : RadixRecord DepthFetchEntry :=
  (encNat (depthFetchKey entry), entry)

def depthFetchRadixInput (p : ℕ × List DepthFetchEntry) : ℕ × List (RadixRecord DepthFetchEntry) :=
  (p.1, p.2.map depthFetchRadixRecord)

def sortDepthFetchEntries (p : ℕ × List DepthFetchEntry) : List DepthFetchEntry :=
  (frontierRadixSort (depthFetchRadixInput p)).map Prod.snd

theorem sortDepthFetchEntries_perm (p : ℕ × List DepthFetchEntry) :
    (sortDepthFetchEntries p).Perm p.2 := by
  have h := (frontierRadixStep_perm (0, (depthFetchRadixInput p).2) p.1).map
    (Prod.snd : RadixRecord DepthFetchEntry → DepthFetchEntry)
  simpa [sortDepthFetchEntries, depthFetchRadixInput, frontierRadixSort, List.map_map,
    depthFetchRadixRecord, Function.comp_def] using h

theorem sortDepthFetchEntries_sorted (p : ℕ × List DepthFetchEntry)
    (h : ∀ e ∈ p.2, (encNat (depthFetchKey e)).length ≤ p.1) :
    (sortDepthFetchEntries p).Pairwise (fun a b => depthFetchKey a ≤ depthFetchKey b) := by
  unfold sortDepthFetchEntries depthFetchRadixInput
  rw [frontierRadixSort_stable, List.map_flatMap, List.pairwise_flatMap]
  have hbucket (j : ℕ) (e : DepthFetchEntry) :
      e ∈ (((p.2.map depthFetchRadixRecord).filter fun a => frontierRadixKey a.1 p.1 == j).map
        Prod.snd) → depthFetchKey e = j := by
    intro hn
    obtain ⟨record, hr, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hr, hk⟩ := List.mem_filter.mp hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have he := beq_iff_eq.mp hk
    rw [depthFetchRadixRecord, frontierRadixKey_eq_ofBits (h a ha)] at he
    exact (Nat.foldr_bit_bits _).symm.trans he
  refine ⟨fun j _ => List.pairwise_iff_forall_sublist.mpr ?_,
    List.pairwise_lt_range.imp (fun {j k} hj a ha b hb => ?_)⟩
  · intro a b hab
    rw [hbucket j a (hab.subset (by simp)), hbucket j b (hab.subset (by simp))]
  · rw [hbucket j a ha, hbucket k b hb]
    exact hj.le

theorem computableInO_depthFetchRadixRecord :
    ComputableInO depthFetchRadixRecord depthFetchEntryEncoding (frontierRadixRecordEncoding depthFetchEntryEncoding)
      (fun p => (depthFetchEntryEncoding p).length) (fun p => (depthFetchEntryEncoding p).length) := by
  let E := depthFetchEntryEncoding
  let N := fun p : DepthFetchEntry => (E p).length
  have ha := ComputableInO.fst encNat (encOption encNat)
  have hd := ComputableInO.snd encNat (encOption encNat)
  have htag : ComputableInO (fun e : DepthFetchEntry => if e.2.isSome then 0 else 1) E encNat N N := by
    have h := hd.optionIsSome.ite (ComputableInO.const (encMid := encNat) 0)
      (ComputableInO.const (encMid := encNat) 1)
    exact h.mono 2 (fun _ => by simp only [N, E, depthFetchEntryEncoding, ite_self]; omega)
      (fun _ => by simp only [N, E, depthFetchEntryEncoding, ite_self]; omega)
  have hadd := ComputableInDegree.natAdd.inO_one
  have hsum := hadd.comp_linear (ha.prod ha)
  have hkey := hadd.comp_linear (hsum.prod htag)
  have hbits : ComputableInDegree (fun n => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have h := (hbits.inO_one.comp_linear hkey).prod (ComputableInO.id' (encMid := E))
  exact h.mono 4 (fun _ => by simp only [N, E, depthFetchEntryEncoding]; omega)
    (fun _ => by simp only [N, E, depthFetchEntryEncoding]; omega)

abbrev depthFetchSortEncoding := encPair encNat (encList depthFetchEntryEncoding)

theorem computableInO_depthFetchRadixInput :
    ComputableInO depthFetchRadixInput depthFetchSortEncoding
      (frontierRadixInputEncoding depthFetchEntryEncoding)
      (fun p => (depthFetchSortEncoding p).length) (fun p => (depthFetchSortEncoding p).length) := by
  let E := encList depthFetchEntryEncoding
  have h := (ComputableInO.fst encNat E).prod
    ((computableInO_mapRecords_linear computableInO_depthFetchRadixRecord).comp_linear (ComputableInO.snd encNat E))
  exact h.mono 2 (fun _ => by unfold depthFetchSortEncoding E; omega)
    (fun _ => by unfold depthFetchSortEncoding E; omega)

def depthFetchSortBudget (d : ℕ) (p : ℕ × List DepthFetchEntry) : ℕ :=
  (depthFetchSortEncoding p).length + frontierRadixSortBudget depthFetchEntryEncoding d (depthFetchRadixInput p)

theorem computableInO_sortDepthFetchEntries :
    ∃ d : ℕ, ComputableInO sortDepthFetchEntries depthFetchSortEncoding (encList depthFetchEntryEncoding)
      (depthFetchSortBudget d) (depthFetchSortBudget d) := by
  obtain ⟨d, hsort⟩ := computableInO_frontierRadixSort depthFetchEntryEncoding
  have hproj := computableInO_mapRecords_linear (ComputableInO.snd encBits depthFetchEntryEncoding)
  exact ⟨d, (hproj.comp_linear hsort).comp' computableInO_depthFetchRadixInput⟩

def depthFetchSortedInput (p : ℕ × List DepthFetchEntry) : DepthFetchInput :=
  (none, sortDepthFetchEntries p)

def depthFetchSorted (p : ℕ × List DepthFetchEntry) : List ℕ :=
  depthFetch (depthFetchSortedInput p).1 (depthFetchSortedInput p).2

theorem depthFetchSorted_eq_filterMap (value : ℕ → ℕ) (p : ℕ × List DepthFetchEntry)
    (hwidth : ∀ e ∈ p.2, (encNat (depthFetchKey e)).length ≤ p.1)
    (hvalues : ∀ a d, (a, some d) ∈ p.2 → d = value a)
    (hcover : ∀ a, (a, none) ∈ p.2 → (a, some (value a)) ∈ p.2) :
    depthFetchSorted p = (sortDepthFetchEntries p).filterMap
      (fun e => if e.2.isSome then none else some (value e.1)) := by
  change depthFetch none (sortDepthFetchEntries p) = _
  have hperm := sortDepthFetchEntries_perm p
  apply depthFetch_eq_filterMap _ _ _ (sortDepthFetchEntries_sorted p hwidth)
  · simp
  · exact fun a d hd => hvalues a d (hperm.mem_iff.mp hd)
  · exact fun a ha => Or.inr (hperm.mem_iff.mpr (hcover a (hperm.mem_iff.mp ha)))

/-- Build the lookup stream from one stored depth per live address and a batch of requests. -/
def depthFetchBatchEntries (value : ℕ → ℕ) (live requests : List ℕ) : List DepthFetchEntry :=
  live.map (fun a => (a, some (value a))) ++ requests.map (fun a => (a, none))

theorem depthFetchSorted_batch (value : ℕ → ℕ) (live requests : List ℕ) (width : ℕ)
    (hcover : ∀ a ∈ requests, a ∈ live)
    (hwidth : ∀ e ∈ depthFetchBatchEntries value live requests, (encNat (depthFetchKey e)).length ≤ width) :
    depthFetchSorted (width, depthFetchBatchEntries value live requests) =
      (sortDepthFetchEntries (width, depthFetchBatchEntries value live requests)).filterMap
        (fun e => if e.2.isSome then none else some (value e.1)) := by
  apply depthFetchSorted_eq_filterMap value _ hwidth
  · intro a d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨b, _, h⟩ := List.mem_map.mp hd
      cases h
      rfl
    · obtain ⟨b, _, h⟩ := List.mem_map.mp hd
      cases h
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, _, h⟩ := List.mem_map.mp ha
      cases h
    · obtain ⟨b, hb, h⟩ := List.mem_map.mp ha
      cases h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a, hcover a hb, rfl⟩)

open Codes.Spielman EccStarProgramMachine in
theorem depthFetchSorted_liveArguments {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (value : ℕ → ℕ) {clock : ℕ} (hclock : circuitDepth C ≤ clock) (hpos : 0 < clock) (width : ℕ)
    (hwidth : ∀ e ∈ depthFetchBatchEntries value (natSweepList C clock)
      ((natSweepList C clock).flatMap (natNodeArgs C)), (encNat (depthFetchKey e)).length ≤ width) :
    let entries := depthFetchBatchEntries value (natSweepList C clock)
      ((natSweepList C clock).flatMap (natNodeArgs C))
    depthFetchSorted (width, entries) = (sortDepthFetchEntries (width, entries)).filterMap
      (fun e => if e.2.isSome then none else some (value e.1)) := by
  apply depthFetchSorted_batch _ _ _ _ _ hwidth
  intro a ha
  obtain ⟨node, hn, ha⟩ := List.mem_flatMap.mp ha
  exact natSweepList_args_closed C hclock hpos hn ha

def depthFetchBudget (e : ℕ) (x : DepthFetchInput) : ℕ :=
  (depthFetchInputEncoding x).length + (x.2.length + 1) * (depthFetchStreamWidth x + 1) ^ e + 1

theorem computableInO_depthFetchSorted :
    ∃ d e : ℕ, ComputableInO depthFetchSorted depthFetchSortEncoding (encList encNat)
      (fun p => (depthFetchSortEncoding p).length + depthFetchSortBudget d p +
        depthFetchBudget e (depthFetchSortedInput p))
      (fun p => (depthFetchSortEncoding p).length + depthFetchSortBudget d p +
        depthFetchBudget e (depthFetchSortedInput p)) := by
  obtain ⟨d, hs⟩ := computableInO_sortDepthFetchEntries
  obtain ⟨c, e, hf⟩ := computableInTimeAndSpace_depthFetch
  have hfetch : ComputableInO (fun x : DepthFetchInput => depthFetch x.1 x.2)
      depthFetchInputEncoding (encList encNat) (depthFetchBudget e) (depthFetchBudget e) := by
    apply ComputableInO.of_bounds hf c
    · intro x
      exact Nat.mul_le_mul_left _ (Nat.le_succ (depthFetchBudget e x))
    · intro x
      apply Nat.mul_le_mul_left
      have hm := Nat.le_mul_of_pos_left ((depthFetchStreamWidth x + 1) ^ e) (Nat.succ_pos x.2.length)
      rw [Nat.succ_eq_add_one] at hm
      unfold depthFetchBudget
      omega
    · intro x
      exact (hf.length_le x).trans (Nat.mul_le_mul_left _ (Nat.le_succ (depthFetchBudget e x)))
  have hp := (ComputableInO.const (encIn := depthFetchSortEncoding) (encMid := depthFetchStateEncoding) none).prod hs
  exact ⟨d, e, hfetch.comp' hp⟩

end PCP.BGHSV05
