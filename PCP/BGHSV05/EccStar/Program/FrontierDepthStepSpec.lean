import PCP.BGHSV05.EccStar.Program.FrontierDepthRequests
import PCP.BGHSV05.EccStar.Program.FrontierDepthReduceSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-! The native sparse depth step implements one circuit depth relaxation. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem depthRoundRequestStream_values {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ) (a d : ℕ)
    (h : (a, some d) ∈ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).map Prod.fst) :
    d = value a := by
  obtain ⟨r, hr, hproj⟩ := List.mem_map.mp h
  obtain ⟨entry, he, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
  rcases List.mem_cons.mp hr with rfl | hr
  · cases hproj
    rfl
  · obtain ⟨a', _, rfl⟩ := List.mem_map.mp hr
    cases hproj

theorem depthRoundRequestStream_covered {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ)
    (hclosed : ∀ a ∈ live, ∀ b ∈ args (s, a), b ∈ live) (a : ℕ)
    (h : (a, none) ∈ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).map Prod.fst) :
    (a, some (value a)) ∈ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).map Prod.fst := by
  obtain ⟨r, hr, hproj⟩ := List.mem_map.mp h
  obtain ⟨entry, he, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  rcases List.mem_cons.mp hr with rfl | hr
  · cases hproj
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    have hab : b = a := congrArg Prod.fst hproj
    have ha := hclosed v hv b hb
    subst b
    exact List.mem_map.mpr ⟨depthRoundStored (a, value a), List.mem_flatMap.mpr
      ⟨(a, value a), List.mem_map.mpr ⟨a, ha, rfl⟩, List.mem_cons_self⟩, rfl⟩

theorem depthRoundRequestStream_fetched {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ) :
    (depthRoundRequestStream args (s, live.map fun v => (v, value v))).filterMap
      (fun e => if e.1.2.isSome then none else some (e.2, value e.1.1)) =
      live.flatMap (fun v => (args (s, v)).map fun a => (v, value a)) := by
  induction live with
  | nil => rfl
  | cons v live ih =>
    simp only [depthRoundRequestStream, List.map_cons, List.flatMap_cons, List.filterMap_append]
    change _ ++ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).filterMap _ = _
    rw [ih]
    congr 1
    simp only [depthRoundRecords, List.filterMap_cons, depthRoundStored, Option.isSome_some,
      ite_true, List.filterMap_map]
    induction args (s, v) with
    | nil => rfl
    | cons b bs ih => exact congrArg (List.cons (v, value b)) ih

theorem depthMaximumAt_append (a : ℕ) (xs ys : List DepthReduceRecord) :
    depthMaximumAt a (xs ++ ys) = max (depthMaximumAt a xs) (depthMaximumAt a ys) := by
  induction xs with
  | nil => simp [depthMaximumAt]
  | cons x xs ih =>
    by_cases h : x.1 = a <;> simp [depthMaximumAt_cons, h, ih, max_assoc]

theorem depthMaximumAt_args {σ : Type} (args : σ × ℕ → List ℕ) (s : σ) (value : ℕ → ℕ)
    (live : List ℕ) (a : ℕ) (hn : live.Nodup) (ha : a ∈ live) :
    depthMaximumAt a (live.flatMap (fun v => (args (s, v)).map fun b => (v, value b + 1))) =
      ((args (s, a)).map fun b => value b + 1).foldr max 0 := by
  induction live with
  | nil => simp at ha
  | cons v rest ih =>
    have ⟨hnv, hnr⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, depthMaximumAt_append]
    by_cases hv : v = a
    · subst v
      have hz : depthMaximumAt a (rest.flatMap (fun v => (args (s, v)).map fun b => (v, value b + 1))) = 0 := by
        apply depthMaximumAt_eq_zero
        intro e he
        obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
        intro hv'
        exact hnv (hv' ▸ hv)
      rw [hz, Nat.max_zero]
      unfold depthMaximumAt
      simp [List.filterMap_map]
    · have hz : depthMaximumAt a ((args (s, v)).map fun b => (v, value b + 1)) = 0 :=
        depthMaximumAt_eq_zero _ _ fun e he => by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
          exact hv
      rw [hz, Nat.zero_max]
      exact ih hnr ((List.mem_cons.mp ha).resolve_left (Ne.symm hv))

theorem depthMaximumAt_seeds (live : List ℕ) (a : ℕ) : depthMaximumAt a (live.map depthSeed) = 0 := by
  induction live with
  | nil => rfl
  | cons v rest ih => simp [depthMaximumAt_cons, depthSeed, ih]

theorem frontierDepthRelaxStep_addresses {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ) (width : ℕ) (hs : live.Pairwise (· < ·))
    (hclosed : ∀ a ∈ live, ∀ b ∈ args (s, a), b ∈ live)
    (hsource : ∀ e ∈ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hdest : ∀ e ∈ (depthAssembleSortInput (depthRoundAssembleInput
        (depthRoundFromTable args (width, s, live.map fun v => (v, value v))))).2,
      (encNat e.1).length ≤ width) :
    ((frontierDepthRelaxStep args (width, s, live.map fun v => (v, value v))).2.2.map Prod.fst) = live := by
  let p := depthRoundFromTable args (width, s, live.map fun v => (v, value v))
  let q := depthRoundAssembleInput p
  have hseed : q.2.1 = live := by
    change (live.map (fun v => (v, value v))).map Prod.fst = live
    rw [List.map_map]
    exact List.map_id live
  have hfetch := depthRouteReturnedInput_perm value (depthRoundFetchInput p) hsource
    (depthRoundRequestStream_values args s live value)
    (depthRoundRequestStream_covered args s live value hclosed)
  change q.2.2.Perm ((depthRoundRequestStream args (s, live.map fun v => (v, value v))).filterMap
    (fun e => if e.1.2.isSome then none else some (e.2, value e.1.1))) at hfetch
  rw [depthRoundRequestStream_fetched] at hfetch
  have hcovered : ∀ r ∈ q.2.2, r.1 ∈ q.2.1 := by
    intro r hr
    obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp (hfetch.mem_iff.mp hr)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact hseed ▸ hv
  exact (depthAssemble_addresses q hdest (hseed.symm ▸ hs) hcovered).trans hseed

theorem sparseDepthAt_of_mem (table : List DepthReduceRecord) (hs : table.Pairwise fun a b => a.1 < b.1)
    (e : DepthReduceRecord) (he : e ∈ table) : sparseDepthAt table e.1 = e.2 := by
  induction table with
  | nil => simp at he
  | cons a rest ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp [sparseDepthAt_cons]
    · have ⟨hmin, hsort⟩ := List.pairwise_cons.mp hs
      rw [sparseDepthAt_cons, ite_eq_right (ne_of_lt (hmin e he))]
      exact ih hsort he

theorem sparseDepthTable_eq_map (table : List DepthReduceRecord) (live : List ℕ) (value : ℕ → ℕ)
    (hkeys : table.map Prod.fst = live) (hs : live.Pairwise (· < ·))
    (hvalue : ∀ a ∈ live, sparseDepthAt table a = value a) :
    table = live.map (fun a => (a, value a)) := by
  have hsort : table.Pairwise fun a b => a.1 < b.1 := List.pairwise_map.mp (hkeys.symm ▸ hs)
  calc
    table = table.map id := (List.map_id table).symm
    _ = (table.map Prod.fst).map (fun a => (a, value a)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      have h := hvalue e.1 (hkeys ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
      exact Prod.ext rfl ((sparseDepthAt_of_mem table hsort e he).symm.trans h)
    _ = _ := by rw [hkeys]

/-- The generated request batch computes the next sparse depth value of every live gate. -/
theorem frontierDepthRelaxStep_lookup {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ) (width : ℕ) (hn : live.Nodup)
    (hclosed : ∀ a ∈ live, ∀ b ∈ args (s, a), b ∈ live)
    (a : ℕ) (ha : a ∈ live)
    (hsource : ∀ e ∈ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hdest : ∀ e ∈ (depthAssembleSortInput (depthRoundAssembleInput
        (depthRoundFromTable args (width, s, live.map fun v => (v, value v))))).2,
      (encNat e.1).length ≤ width) :
    sparseDepthAt (frontierDepthRelaxStep args (width, s, live.map fun v => (v, value v))).2.2 a =
      ((args (s, a)).map fun b => value b + 1).foldr max 0 := by
  have h := frontierDepthRound_lookup value (depthRoundFromTable args (width, s, live.map fun v => (v, value v)))
    hsource (depthRoundRequestStream_values args s live value)
    (depthRoundRequestStream_covered args s live value hclosed) hdest a
  have hseed : (live.map (fun v => (v, value v))).map Prod.fst = live := by
    rw [List.map_map]
    exact List.map_id live
  change sparseDepthAt (frontierDepthRelaxStep args (width, s, live.map fun v => (v, value v))).2.2 a =
    depthMaximumAt a (((live.map (fun v => (v, value v))).map Prod.fst).map depthSeed ++
        ((depthRoundRequestStream args (s, live.map fun v => (v, value v))).filterMap
          (fun e => if e.1.2.isSome then none else some (e.2, value e.1.1))).map depthSuccessor) at h
  rw [h, hseed, depthRoundRequestStream_fetched, depthMaximumAt_append, depthMaximumAt_seeds, Nat.zero_max]
  simp only [List.map_flatMap, List.map_map]
  exact depthMaximumAt_args args s value live a hn ha

theorem foldr_max_succ_depths (args : List ℕ) (value : ℕ → ℕ) :
    (args.map fun a => value a + 1).foldr max 0 =
      if args = [] then 0 else (args.map value).foldr max 0 + 1 := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.cons_ne_nil, ite_false, ih]
    cases rest with
    | nil => simp
    | cons b rest =>
      simp only [List.cons_ne_nil, ite_false]
      omega

open Codes.Spielman EccStarProgramMachine in
theorem frontierDepthRelaxStep_circuit_lookup {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (value : ℕ → ℕ) (width k : ℕ)
    (hclock : circuitDepth C ≤ k + 1) (a : ℕ) (ha : a ∈ natSweepList C (k + 1))
    (hsource : ∀ e ∈ (depthRoundRequestStream (fun p : Unit × ℕ => natNodeArgs C p.2)
        ((), (natSweepList C (k + 1)).map fun v => (v, value v))).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hdest : ∀ e ∈ (depthAssembleSortInput (depthRoundAssembleInput
        (depthRoundFromTable (fun p : Unit × ℕ => natNodeArgs C p.2)
          (width, (), (natSweepList C (k + 1)).map fun v => (v, value v))))).2,
      (encNat e.1).length ≤ width) :
    sparseDepthAt (frontierDepthRelaxStep (fun p : Unit × ℕ => natNodeArgs C p.2)
      (width, (), (natSweepList C (k + 1)).map fun v => (v, value v))).2.2 a = natDepthStep C value a := by
  rw [frontierDepthRelaxStep_lookup _ _ _ _ _ (nodup_natSweepList C k)
    (fun _ hv _ hb => natSweepList_args_closed C hclock (Nat.succ_pos _) hv hb) a ha hsource hdest]
  exact foldr_max_succ_depths _ _

open Codes.Spielman EccStarProgramMachine in
theorem frontierDepthRelaxStep_circuit_table {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (value : ℕ → ℕ) (width k : ℕ)
    (hclock : circuitDepth C ≤ k + 1)
    (hsource : ∀ e ∈ (depthRoundRequestStream (fun p : Unit × ℕ => natNodeArgs C p.2)
        ((), (natSweepList C (k + 1)).map fun v => (v, value v))).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hdest : ∀ e ∈ (depthAssembleSortInput (depthRoundAssembleInput
        (depthRoundFromTable (fun p : Unit × ℕ => natNodeArgs C p.2)
          (width, (), (natSweepList C (k + 1)).map fun v => (v, value v))))).2,
      (encNat e.1).length ≤ width) :
    (frontierDepthRelaxStep (fun p : Unit × ℕ => natNodeArgs C p.2)
      (width, (), (natSweepList C (k + 1)).map fun v => (v, value v))).2.2 =
      (natSweepList C (k + 1)).map (fun v => (v, natDepthStep C value v)) := by
  have hs : (natSweepList C (k + 1)).Pairwise (· < ·) := by
    rw [natSweepList_succ, natSweepRound]
    exact (Finset.sortedLT_sort _).pairwise
  refine sparseDepthTable_eq_map _ _ _ ?_ hs ?_
  · exact frontierDepthRelaxStep_addresses _ _ _ _ _ hs
      (fun _ hv _ hb => natSweepList_args_closed C hclock (Nat.succ_pos _) hv hb) hsource hdest
  · exact fun a ha => frontierDepthRelaxStep_circuit_lookup C value width k hclock a ha hsource hdest

theorem depthRoundRequestStream_address_mem {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ)
    (hclosed : ∀ a ∈ live, ∀ b ∈ args (s, a), b ∈ live)
    (e : DepthFetchEntry)
    (he : e ∈ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).map Prod.fst) :
    e.1 ∈ live := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  obtain ⟨entry, hentry, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hentry
  rcases List.mem_cons.mp hr with rfl | harg
  · exact hv
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp harg
    exact hclosed v hv b hb

theorem depthRoundSourceWidth {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ) (width : ℕ)
    (hclosed : ∀ a ∈ live, ∀ b ∈ args (s, a), b ∈ live)
    (hwidth : ∀ a ∈ live, a < 2 ^ width) :
    ∀ e ∈ (depthRoundRequestStream args (s, live.map fun v => (v, value v))).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width + 1 := by
  intro e he
  have ha := hwidth e.1 (depthRoundRequestStream_address_mem args s live value hclosed e he)
  apply length_encNat_le_of_lt_two_pow
  rw [pow_succ]
  unfold depthFetchKey
  split <;> omega

theorem depthRoundDestinationWidth {σ : Type} (args : σ × ℕ → List ℕ) (s : σ)
    (live : List ℕ) (value : ℕ → ℕ) (width : ℕ)
    (hclosed : ∀ a ∈ live, ∀ b ∈ args (s, a), b ∈ live)
    (hwidth : ∀ a ∈ live, a < 2 ^ width) :
    ∀ e ∈ (depthAssembleSortInput (depthRoundAssembleInput
        (depthRoundFromTable args (width + 1, s, live.map fun v => (v, value v))))).2,
      (encNat e.1).length ≤ width + 1 := by
  let src := depthRoundRequestStream args (s, live.map fun v => (v, value v))
  let out := (depthRouteReturnedInput (width + 1, src)).2
  have hfetch := depthRouteReturnedInput_perm value (width + 1, src)
    (depthRoundSourceWidth args s live value width hclosed hwidth)
    (depthRoundRequestStream_values args s live value)
    (depthRoundRequestStream_covered args s live value hclosed)
  change out.Perm (src.filterMap _) at hfetch
  unfold src at hfetch
  rw [depthRoundRequestStream_fetched] at hfetch
  intro e he
  have hproj : (live.map (fun v => (v, value v))).map Prod.fst = live := by
    rw [List.map_map]
    exact List.map_id live
  change e ∈ ((live.map (fun v => (v, value v))).map Prod.fst).map depthSeed ++ out.map depthSuccessor at he
  rw [hproj] at he
  have hmem : e.1 ∈ live := by
    rcases (List.mem_append (s := live.map depthSeed) (t := out.map depthSuccessor)).mp he with h | h
    · obtain ⟨a, ha, h⟩ := (List.mem_map (f := depthSeed) (l := live)).mp h
      rw [← h]
      exact ha
    · obtain ⟨r, hr, h⟩ := (List.mem_map (f := depthSuccessor) (l := out)).mp h
      obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp (hfetch.mem_iff.mp hr)
      obtain ⟨b, _, h'⟩ := List.mem_map.mp hr
      rw [← h, ← h']
      exact ha
  exact (length_encNat_le_of_lt_two_pow (hwidth _ hmem)).trans (Nat.le_succ _)

open Codes.Spielman EccStarProgramMachine in
theorem frontierDepthRelaxStep_circuit {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (value : ℕ → ℕ) (width k : ℕ)
    (hclock : circuitDepth C ≤ k + 1) (hw : C.nNodes ≤ 2 ^ width) :
    (frontierDepthRelaxStep (fun p : Unit × ℕ => natNodeArgs C p.2)
      (width + 1, (), (natSweepList C (k + 1)).map fun v => (v, value v))).2.2 =
      (natSweepList C (k + 1)).map (fun v => (v, natDepthStep C value v)) := by
  let live := natSweepList C (k + 1)
  have hwidth : ∀ a ∈ live, a < 2 ^ width := by
    intro a ha
    change a ∈ natSweepList C (k + 1) at ha
    rw [← map_val_sweepList C k] at ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.isLt.trans_le hw
  have hclosed : ∀ a ∈ live, ∀ b ∈ natNodeArgs C a, b ∈ live :=
    fun _ ha _ hb => natSweepList_args_closed C hclock (Nat.succ_pos _) ha hb
  exact frontierDepthRelaxStep_circuit_table C value (width + 1) k hclock
    (depthRoundSourceWidth _ () live value width hclosed hwidth)
    (depthRoundDestinationWidth _ () live value width hclosed hwidth)

open Codes.Spielman EccStarProgramMachine in
theorem frontierDepthRelax_iterate_circuit {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (width k rounds : ℕ)
    (hclock : circuitDepth C ≤ k + 1) (hw : C.nNodes ≤ 2 ^ width) :
    let live := natSweepList C (k + 1)
    (frontierDepthRelaxStep (fun p : Unit × ℕ => natNodeArgs C p.2))^[rounds]
      (width + 1, (), live.map fun v => (v, 0)) =
      (width + 1, (), live.map fun v => (v, natDepthRelax C rounds v)) := by
  intro live
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', ih]
    have ht := frontierDepthRelaxStep_circuit C (natDepthRelax C rounds) width k hclock hw
    have hnext : natDepthRelax C (rounds + 1) = natDepthStep C (natDepthRelax C rounds) := by
      unfold natDepthRelax
      rw [Function.iterate_succ_apply']
    rw [hnext]
    exact congrArg (fun table => (width + 1, (), table)) ht

end PCP.BGHSV05
