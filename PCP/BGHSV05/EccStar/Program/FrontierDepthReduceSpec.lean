import PCP.BGHSV05.EccStar.Program.FrontierDepthAssemble

/-! Correctness of the destination reducer on sorted records. -/

namespace PCP.BGHSV05

def depthMaximumAt (a : ℕ) (records : List DepthReduceRecord) : ℕ :=
  (records.filterMap fun e => if e.1 = a then some e.2 else none).foldr max 0

theorem depthMaximumAt_cons (a : ℕ) (e : DepthReduceRecord) (records : List DepthReduceRecord) :
    depthMaximumAt a (e :: records) =
      if e.1 = a then max e.2 (depthMaximumAt a records) else depthMaximumAt a records := by
  by_cases h : e.1 = a <;> simp [depthMaximumAt, h]

theorem depthMaximumAt_eq_zero (a : ℕ) (records : List DepthReduceRecord)
    (h : ∀ e ∈ records, e.1 ≠ a) : depthMaximumAt a records = 0 := by
  induction records with
  | nil => rfl
  | cons e rest ih =>
    simp only [depthMaximumAt_cons, h e List.mem_cons_self, ite_false]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem sparseDepthAt_cons (a : ℕ) (e : DepthReduceRecord) (records : List DepthReduceRecord) :
    sparseDepthAt (e :: records) a = if e.1 = a then e.2 else sparseDepthAt records a := by
  by_cases h : e.1 = a <;> simp [sparseDepthAt, h]

theorem depthReduce_lookup (a : ℕ) (state : DepthReduceState) (records : List DepthReduceRecord)
    (hs : records.Pairwise fun p q => p.1 ≤ q.1)
    (hp : ∀ s ∈ state.toList, ∀ e ∈ records, s.1 ≤ e.1) :
    sparseDepthAt (depthReduce state (records.map some ++ [none])) a =
      depthMaximumAt a (state.toList ++ records) := by
  induction records generalizing state with
  | nil =>
    cases state with
    | none => rfl
    | some s =>
      simp only [List.map_nil, List.nil_append, depthReduce, depthReduceEmit,
        depthReduceSame, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ite_false, Option.toList_some, List.append_nil, sparseDepthAt_cons, depthMaximumAt_cons]
      by_cases h : s.1 = a <;> simp [h, sparseDepthAt, depthMaximumAt]
  | cons e rest ih =>
    have ⟨he, hrest⟩ := List.pairwise_cons.mp hs
    cases state with
    | none =>
      change sparseDepthAt (depthReduce (some e) (rest.map some ++ [none])) a = _
      exact ih (some e) hrest (by simpa using he)
    | some s =>
      by_cases hkey : s.1 = e.1
      · have hi := ih (some (e.1, max s.2 e.2)) hrest (by simpa using he)
        simp only [List.map_cons, List.cons_append, depthReduce, depthReduceEmit, depthReduceNext,
          depthReduceSame, Option.isSome_some, Option.getD_some, Bool.true_and, hkey,
          beq_self_eq_true, ite_true, List.nil_append, Option.toList_some]
        rw [hi]
        simp only [Option.toList_some, List.singleton_append, depthMaximumAt_cons, hkey]
        split <;> simp [max_assoc, *]
      · have hse : s.1 < e.1 := lt_of_le_of_ne (hp s (by simp) e List.mem_cons_self) hkey
        have hi := ih (some e) hrest (by simpa using he)
        simp only [List.map_cons, List.cons_append, depthReduce, depthReduceEmit, depthReduceNext,
          depthReduceSame, Option.isSome_some, Option.getD_some, Bool.true_and, beq_iff_eq,
          hkey, ite_false, Option.toList_some, List.nil_append, sparseDepthAt_cons]
        rw [hi]
        change (if s.1 = a then s.2 else depthMaximumAt a (e :: rest)) =
          depthMaximumAt a (s :: e :: rest)
        rw [depthMaximumAt_cons a s]
        by_cases ha : s.1 = a
        · have hz : depthMaximumAt a (e :: rest) = 0 := by
            apply depthMaximumAt_eq_zero
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · omega
            · have := he r hr
              omega
          simp [ha, hz]
        · simp [ha]

theorem depthMaximumAt_perm (a : ℕ) {rs ts : List DepthReduceRecord} (h : rs.Perm ts) :
    depthMaximumAt a rs = depthMaximumAt a ts := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp only [depthMaximumAt_cons, ih]
  | swap r t rs =>
    by_cases hr : r.1 = a <;> by_cases ht : t.1 = a <;>
      simp [depthMaximumAt_cons, hr, ht, max_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem depthReduce_addresses (state : DepthReduceState) (records : List DepthReduceRecord) :
    (depthReduce state (records.map some ++ [none])).map Prod.fst =
      (state.map Prod.fst).toList ++ dedupLiveAddressesFrom (state.map Prod.fst) (records.map Prod.fst) := by
  induction records generalizing state with
  | nil => cases state <;> rfl
  | cons e rest ih =>
    cases state with
    | none =>
      change (depthReduce (some e) (rest.map some ++ [none])).map Prod.fst =
        e.1 :: dedupLiveAddressesFrom (some e.1) (rest.map Prod.fst)
      exact ih (some e)
    | some s =>
      by_cases h : s.1 = e.1
      · simp only [List.map_cons, List.cons_append, depthReduce, depthReduceEmit, depthReduceNext,
          depthReduceSame, Option.isSome_some, Option.getD_some, Bool.true_and, h,
          beq_self_eq_true, ite_true, List.nil_append, Option.map_some, Option.toList_some,
          dedupLiveAddressesFrom]
        exact ih (some (e.1, max s.2 e.2))
      · simp only [List.map_cons, List.cons_append, depthReduce, depthReduceEmit, depthReduceNext,
          depthReduceSame, Option.isSome_some, Option.getD_some, Bool.true_and, beq_iff_eq,
          Option.some.injEq, h, ite_false, Option.map_some, Option.toList_some, dedupLiveAddressesFrom]
        exact congrArg (List.cons s.1) (ih (some e))

open Turing.MultiTapeTM in
theorem depthAssemble_lookup (a : ℕ) (x : DepthAssembleInput)
    (hw : ∀ e ∈ (depthAssembleSortInput x).2, (encNat e.1).length ≤ x.1) :
    sparseDepthAt (depthAssemble x) a =
      depthMaximumAt a (x.2.1.map depthSeed ++ x.2.2.map depthSuccessor) := by
  have hsort := depthReturnSorted_order (depthAssembleSortInput x) hw
  have h := depthReduce_lookup a none (depthReturnSorted (depthAssembleSortInput x)) hsort (by simp)
  exact h.trans (depthMaximumAt_perm a (depthReturnSorted_perm (depthAssembleSortInput x)))

open Turing.MultiTapeTM in
theorem depthAssemble_addresses (x : DepthAssembleInput)
    (hw : ∀ e ∈ (depthAssembleSortInput x).2, (encNat e.1).length ≤ x.1)
    (hs : x.2.1.Pairwise (· < ·)) (hcovered : ∀ r ∈ x.2.2, r.1 ∈ x.2.1) :
    (depthAssemble x).map Prod.fst = x.2.1 := by
  let p := depthAssembleSortInput x
  let sorted := depthReturnSorted p
  have hsort : (sorted.map Prod.fst).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (depthReturnSorted_order p hw)
  have hp := (depthReturnSorted_perm p).map (Prod.fst : DepthReduceRecord → ℕ)
  change (depthReduce none (sorted.map some ++ [none])).map Prod.fst = _
  rw [depthReduce_addresses]
  change dedupLiveAddressesFrom none (sorted.map Prod.fst) = _
  obtain ⟨horder, hmem⟩ := dedupLiveAddressesFrom_spec hsort none (by simp)
  apply horder.eq_of_mem_iff hs
  intro a
  rw [hmem, hp.mem_iff]
  constructor
  · intro ⟨ha, _⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.mp ha
    change r ∈ x.2.1.map depthSeed ++ x.2.2.map depthSuccessor at hr
    rw [← he]
    have hm : r ∈ x.2.1.map depthSeed ∨ r ∈ x.2.2.map depthSuccessor := List.mem_append.mp hr
    rcases hm with hseed | hresult
    · obtain ⟨v, hv, h⟩ := (List.mem_map (f := depthSeed) (l := x.2.1)).mp hseed
      rw [← h]
      exact hv
    · obtain ⟨v, hv, h⟩ := (List.mem_map (f := depthSuccessor) (l := x.2.2)).mp hresult
      rw [← h]
      exact hcovered v hv
  · intro ha
    exact ⟨List.mem_map.mpr ⟨depthSeed a, List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩), rfl⟩,
      by simp⟩

open Turing.MultiTapeTM in
theorem frontierDepthRound_lookup (value : ℕ → ℕ) (x : DepthRoundInput)
    (hsource : ∀ e ∈ x.2.2.map Prod.fst, (encNat (depthFetchKey e)).length ≤ x.1)
    (hvalues : ∀ a d, (a, some d) ∈ x.2.2.map Prod.fst → d = value a)
    (hcover : ∀ a, (a, none) ∈ x.2.2.map Prod.fst → (a, some (value a)) ∈ x.2.2.map Prod.fst)
    (hdest : ∀ e ∈ (depthAssembleSortInput (depthRoundAssembleInput x)).2, (encNat e.1).length ≤ x.1)
    (a : ℕ) :
    sparseDepthAt (frontierDepthRound x) a = depthMaximumAt a
      (x.2.1.map depthSeed ++
        (x.2.2.filterMap fun e => if e.1.2.isSome then none else some (e.2, value e.1.1)).map depthSuccessor) := by
  have hr := depthRouteReturnedInput_perm value (depthRoundFetchInput x) hsource hvalues hcover
  have hp := (hr.map depthSuccessor).append_left (x.2.1.map depthSeed)
  exact (depthAssemble_lookup a (depthRoundAssembleInput x) hdest).trans (depthMaximumAt_perm a hp)

end PCP.BGHSV05
