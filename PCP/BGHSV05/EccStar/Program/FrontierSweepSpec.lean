import PCP.BGHSV05.EccStar.Program.LiveSweep
import PCP.BGHSV05.EccStar.Program.FrontierHeader
import PCP.BGHSV05.EccStar.Program.FrontierEmit
import PCP.BGHSV05.EccStar.Program.FrontierStrongSeed
import PCP.BGHSV05.EccStar.Program.Descriptor.Layer

/-! The native request header selects the exact circuit and sweep budget for record generation. -/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.VariableLength EccStarProgramMachine Turing.MultiTapeTM

theorem frontierDepthAfterSweep_round_length_le (D : StrongRecursiveData) (scale width k j W : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hj : j ≤ k + 1) (hw' : width ≤ W) (hs : (encNat scale).length ≤ W)
    (hd : (encNat (k + 1)).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let p := (((scale, width), natOutputList C), k + 1)
    let state := frontierDepthRelaxLoop (eccSparseNodeArgs D)
      ((frontierDepthAfterSweepInput (eccSparseNodeArgs D) p).1, j)
    (depthRelaxEncoding encNat state).length ≤
      4 * W + 5 + (natSweepList C (k + 1)).length * (6 * W + 3) := by
  dsimp only
  rw [frontierDepthAfterSweep_round_circuit D scale width k j hclock hw]
  let C := spielmanSystematicCircuit D scale
  let live := natSweepList C (k + 1)
  let table := live.map (fun v => (v, natDepthRelax C j v))
  have hrows : ∀ r ∈ table, (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have ha := (length_encNat_mono (natSweepList_mem_lt C _ hv).le).trans (hw.trans hw')
    have hb := (length_encNat_mono ((natDepthRelax_le_rounds C j v).trans hj)).trans hd
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have ht := length_encList_le depthRouteResultEncoding table hrows
  have hn : (encNat (width + 1)).length ≤ W + 1 :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width + 1))).trans
      (Nat.add_le_add_right hw' 1)
  change (depthRelaxEncoding encNat (width + 1, scale, table)).length ≤
    4 * W + 5 + live.length * (6 * W + 3)
  simp only [depthRelaxEncoding, length_encPair]
  rw [show table.length = live.length by simp [table]] at ht
  have hlen : live.length * (2 * (3 * W + 1) + 1) = live.length * (6 * W + 3) := by ring
  rw [hlen] at ht
  omega

theorem depthRoundRequestBudget_circuit_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (scale k j W g : ℕ) (hn : (encNat C.nNodes).length ≤ W)
    (hs : (encNat scale).length ≤ W) (hj : (encNat j).length ≤ W) :
    let live := natSweepList C k
    let table := live.map (fun v => (v, natDepthRelax C j v))
    depthRoundRequestBudget encNat g (scale, table) ≤
      2 * W + 2 + live.length * (6 * W + 3) +
        (live.length + 1) * (4 * W + 2) ^ g := by
  intro live table
  have hrows : ∀ r ∈ table, (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have ha := (length_encNat_mono (natSweepList_mem_lt C k hv).le).trans hn
    have hb := (length_encNat_mono (natDepthRelax_le_rounds C j v)).trans hj
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have ht := length_encList_le depthRouteResultEncoding table hrows
  have hlen : table.length = live.length := List.length_map _
  have hm : listMax (fun r => (depthRouteResultEncoding r).length) table ≤ 3 * W + 1 :=
    listMax_le hrows
  have hp : (depthRoundRequestWidth encNat (scale, table) + 1) ^ g ≤ (4 * W + 2) ^ g := by
    apply Nat.pow_le_pow_left _ g
    simp only [depthRoundRequestWidth]
    omega
  have hprod := Nat.mul_le_mul_left (live.length + 1) hp
  rw [hlen, show 2 * (3 * W + 1) + 1 = 6 * W + 3 by omega] at ht
  simp only [depthRoundRequestBudget, depthRoundRequestEncoding, length_encPair, hlen]
  omega

theorem depthRoundRequestStream_circuit_length_le (D : StrongRecursiveData) (scale : ℕ)
    (table : List DepthReduceRecord) :
    (depthRoundRequestStream (eccSparseNodeArgs D) (scale, table)).length ≤ 3 * table.length := by
  induction table with
  | nil => simp [depthRoundRequestStream]
  | cons row table ih =>
    have hargs := length_natNodeArgs_le (spielmanSystematicCircuit D scale) row.1
    change (eccSparseNodeArgs D (scale, row.1)).length ≤ 2 at hargs
    simp only [depthRoundRequestStream, List.flatMap_cons, List.length_append, depthRoundRecords,
      List.length_cons, List.length_map] at ⊢
    simp only [depthRoundRequestStream, depthRoundRecords] at ih
    omega

theorem depthRoundRequestStream_circuit_rowWidth (D : StrongRecursiveData) (scale k j W : ℕ)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ W)
    (hj : (encNat j).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let table := (natSweepList C k).map fun v => (v, natDepthRelax C j v)
    ∀ r ∈ depthRoundRequestStream (eccSparseNodeArgs D) (scale, table),
      (depthRouteEntryEncoding r).length ≤ 6 * W + 5 := by
  intro C table r hr
  obtain ⟨row, hrow, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrow
  have ha := (length_encNat_mono (natSweepList_mem_lt C k hv).le).trans hn
  rcases List.mem_cons.mp hr with rfl | harg
  · have hd := (length_encNat_mono (natDepthRelax_le_rounds C j v)).trans hj
    simp only [depthRoundStored, depthRouteEntryEncoding, depthFetchEntryEncoding, length_encPair,
      encOption_some, List.length_cons]
    have hz : (encNat 0).length = 0 := rfl
    omega
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp harg
    have hab := (length_encNat_mono (eccSparseNodeArgs_mem_lt D (scale, v) ha').le).trans hn
    simp only [depthRoundRequest, depthRouteEntryEncoding, depthFetchEntryEncoding, length_encPair,
      encOption_none, List.length_nil]
    omega

theorem depthRoundFetchBudget_circuit_le (D : StrongRecursiveData) (scale width k j W a b : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hw : width ≤ W) (hj : (encNat j).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let table := live.map fun v => (v, natDepthRelax C j v)
    depthRouteFetchBudget a b (depthRoundFetchInput
      (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))) ≤
      35 * ((3 * live.length + 1) * (4 * (6 * W + 5) + 5) ^ max (max a 1 + 1) (max b 1)) := by
  intro C live table
  have hclosed : ∀ u ∈ live, ∀ v ∈ eccSparseNodeArgs D (scale, u), v ∈ live :=
    fun _ hu _ hv => natSweepList_args_closed C hclock (Nat.succ_pos _) hu hv
  have hwidth : ∀ u ∈ live, u < 2 ^ width := by
    intro u hu
    have hN : C.nNodes < 2 ^ width := by
      apply Nat.size_le.mp
      exact length_encNat_eq_size C.nNodes ▸ hn
    exact (natSweepList_mem_lt C _ hu).trans hN
  have hkey := depthRoundSourceWidth (eccSparseNodeArgs D) scale live (natDepthRelax C j)
    width hclosed hwidth
  have hrows := depthRoundRequestStream_circuit_rowWidth D scale (k + 1) j W (hn.trans hw) hj
  let p := depthRoundFetchInput (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))
  have hb := depthRouteFetchBudget_le a b p (6 * W + 5) (by change width + 1 ≤ _; omega)
    hrows (fun r hr => (hkey r.1 (List.mem_map_of_mem hr)).trans (by omega))
  have hl := depthRoundRequestStream_circuit_length_le D scale table
  rw [show table.length = live.length by simp [table]] at hl
  exact hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hl 1)))

theorem depthRoundAssembleInput_circuit_perm (D : StrongRecursiveData) (scale width k j : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let val := natDepthRelax C j
    let table := live.map fun v => (v, val v)
    (depthRoundAssembleInput (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))).2.2.Perm
      (live.flatMap fun v => (eccSparseNodeArgs D (scale, v)).map fun a => (v, val a)) := by
  intro C live val table
  have hclosed : ∀ u ∈ live, ∀ v ∈ eccSparseNodeArgs D (scale, u), v ∈ live :=
    fun _ hu _ hv => natSweepList_args_closed C hclock (Nat.succ_pos _) hu hv
  have hwidth : ∀ u ∈ live, u < 2 ^ width := by
    intro u hu
    have hN : C.nNodes < 2 ^ width := Nat.size_le.mp (length_encNat_eq_size C.nNodes ▸ hn)
    exact (natSweepList_mem_lt C _ hu).trans hN
  let src := depthRoundRequestStream (eccSparseNodeArgs D) (scale, table)
  have hf := depthRouteReturnedInput_perm val (width + 1, src)
    (depthRoundSourceWidth _ scale live val width hclosed hwidth)
    (depthRoundRequestStream_values _ scale live val)
    (depthRoundRequestStream_covered _ scale live val hclosed)
  change (depthRouteReturnedInput (width + 1, src)).2.Perm _
  simpa only [src, table, depthRoundRequestStream_fetched] using hf

theorem depthRoundAssembleInput_circuit_length_le (D : StrongRecursiveData) (scale width k j : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let table := live.map fun v => (v, natDepthRelax C j v)
    let q := depthRoundAssembleInput (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))
    (depthAssembleSortInput q).2.length ≤ 3 * live.length := by
  intro C live table q
  have hp := (depthRoundAssembleInput_circuit_perm D scale width k j hclock hn).length_eq
  change q.2.2.length = (live.flatMap fun v =>
    (eccSparseNodeArgs D (scale, v)).map fun a => (v, natDepthRelax C j a)).length at hp
  have hcount : ∀ l : List ℕ, (l.flatMap fun v =>
      (eccSparseNodeArgs D (scale, v)).map fun a => (v, natDepthRelax C j a)).length ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      have := eccSparseNodeArgs_length D (scale, v)
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      omega
  change ((table.map Prod.fst).map depthSeed ++ q.2.2.map depthSuccessor).length ≤ _
  simp only [List.length_append, List.length_map, table, hp]
  have := hcount live
  omega

theorem depthRoundAssembleSort_circuit_fields (D : StrongRecursiveData) (scale width k j W : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hw : width ≤ W) (hj : (encNat (j + 1)).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let table := live.map fun v => (v, natDepthRelax C j v)
    let q := depthRoundAssembleInput (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))
    let p := depthAssembleSortInput q
    ∀ r ∈ p.2, (encNat r.1).length ≤ W ∧ (encNat r.2).length ≤ W := by
  intro C live table q p
  have hp := depthRoundAssembleInput_circuit_perm D scale width k j hclock hn
  have hkey (v : ℕ) (hv : v ∈ live) : (encNat v).length ≤ W :=
    (length_encNat_mono (natSweepList_mem_lt C _ hv).le).trans (hn.trans hw)
  show ∀ r ∈ p.2, (encNat r.1).length ≤ W ∧ (encNat r.2).length ≤ W
  ·
    intro r hr
    change r ∈ (table.map Prod.fst).map depthSeed ++ q.2.2.map depthSuccessor at hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact ⟨hkey u hu, (length_encNat_mono (Nat.zero_le _)).trans hj⟩
    · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp (hp.mem_iff.mp hrow)
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨hkey v hv, (length_encNat_mono (Nat.add_le_add_right (natDepthRelax_le_rounds C j a) 1)).trans hj⟩

theorem depthRoundAssembleSort_circuit_le (D : StrongRecursiveData) (scale width k j W d : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hw : width ≤ W) (hj : (encNat (j + 1)).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let table := live.map fun v => (v, natDepthRelax C j v)
    let q := depthRoundAssembleInput (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))
    let p := depthAssembleSortInput q
    (depthReturnSortEncoding p).length + frontierRadixSortBudget depthRouteResultEncoding d
      (depthReturnRadixInput p) ≤ 10 * ((3 * live.length + 1) * (4 * (3 * W + 1) + 5) ^ (max d 1 + 1)) := by
  intro C live table q p
  have hfields := depthRoundAssembleSort_circuit_fields D scale width k j W hclock hn hw hj
  have hb := binaryKeyRadixBudget_le depthRouteResultEncoding Prod.fst d p (3 * W + 1)
    (by change width + 1 ≤ _; omega)
    (fun r hr => by
      obtain ⟨ha, hd⟩ := hfields r hr
      simp only [depthRouteResultEncoding, length_encPair]
      omega)
    (fun r hr => (hfields r hr).1.trans (by omega))
  exact hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (depthRoundAssembleInput_circuit_length_le D scale width k j hclock hn) 1)))

theorem depthRoundReduce_circuit_le (D : StrongRecursiveData) (scale width k j W e : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hw : width ≤ W) (hj : (encNat (j + 1)).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let table := live.map fun v => (v, natDepthRelax C j v)
    let q := depthRoundAssembleInput (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))
    let p := depthAssembleSortInput q
    let r := depthAssembleReduceInput q
    (encList depthRouteResultEncoding (depthReturnSorted p)).length +
      (depthReduceInputEncoding r).length + (r.2.length + 1) * (depthReduceWidth r + 1) ^ e + 1 ≤
      (3 * live.length + 2) * (12 * W + 8 + (3 * W + 4) ^ e) + 4 := by
  intro C live table q p r
  let rows := depthReturnSorted p
  have hperm := depthReturnSorted_perm p
  have hfields := depthRoundAssembleSort_circuit_fields D scale width k j W hclock hn hw hj
  have hrows : ∀ a ∈ rows, (depthRouteResultEncoding a).length ≤ 3 * W + 1 := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := hfields a (hperm.mem_iff.mp ha)
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have hstates : ∀ a ∈ r.2, (depthReduceStateEncoding a).length ≤ 3 * W + 2 := by
    intro a ha
    change a ∈ rows.map some ++ [none] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ha
      have := hrows row hr
      simp only [depthReduceStateEncoding, encOption_some, List.length_cons]
      omega
    · have h : a = none := List.mem_singleton.mp ha
      subst a
      simp [depthReduceStateEncoding, encOption_none]
  have hlen : rows.length ≤ 3 * live.length := hperm.length_eq.le.trans
    (depthRoundAssembleInput_circuit_length_le D scale width k j hclock hn)
  have hrlen : r.2.length = rows.length + 1 := by simp [r, depthAssembleReduceInput, rows, p]
  have hrowBits := length_encList_le depthRouteResultEncoding rows hrows
  have hstateBits := length_encList_le depthReduceStateEncoding r.2 hstates
  have hmax : listMax (fun a => (depthReduceStateEncoding a).length) r.2 ≤ 3 * W + 2 :=
    listMax_le hstates
  have hwidth : depthReduceWidth r + 1 ≤ 3 * W + 4 := by
    have hnone : (depthReduceStateEncoding none).length ≤ 1 := by decide
    change (depthReduceStateEncoding none).length +
      listMax (fun a => (depthReduceStateEncoding a).length) r.2 + 1 ≤ _
    exact (Nat.add_le_add_right (Nat.add_le_add hnone hmax) 1).trans (by omega)
  have hpow := Nat.mul_le_mul (show r.2.length + 1 ≤ 3 * live.length + 2 by omega)
    (Nat.pow_le_pow_left hwidth e)
  have hrowBits' := hrowBits.trans (Nat.mul_le_mul_right _ hlen)
  have hstateBits' := hstateBits.trans (Nat.mul_le_mul_right _ (show r.2.length ≤ 3 * live.length + 2 by omega))
  have hrBits : (depthReduceInputEncoding r).length =
      1 + (encList depthReduceStateEncoding r.2).length := by
    simp only [depthReduceInputEncoding, length_encPair]
    rfl
  change (encList depthRouteResultEncoding rows).length + (depthReduceInputEncoding r).length + _ + 1 ≤ _
  rw [hrBits]
  rw [Nat.mul_add]
  have hbits := Nat.mul_le_mul_right (2 * (3 * W + 1) + 1) (show 3 * live.length ≤ 3 * live.length + 2 by omega)
  rw [show 12 * W + 8 = (2 * (3 * W + 1) + 1) + (2 * (3 * W + 2) + 1) by omega,
    Nat.mul_add]
  omega

theorem depthRoundFromTable_circuit_length_le (D : StrongRecursiveData) (scale width k j W : ℕ)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ W)
    (hw : width ≤ W) (hj : (encNat j).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C k
    let table := live.map fun v => (v, natDepthRelax C j v)
    (depthRoundEncoding (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))).length ≤
      2 * W + 4 + 2 * (live.length * (2 * W + 1)) + 3 * live.length * (12 * W + 11) := by
  intro C live table
  let rows := depthRoundRequestStream (eccSparseNodeArgs D) (scale, table)
  have hrows : ∀ r ∈ rows, (depthRouteEntryEncoding r).length ≤ 6 * W + 5 :=
    depthRoundRequestStream_circuit_rowWidth D scale k j W hn hj
  have haddr : ∀ v ∈ live, (encNat v).length ≤ W := fun v hv =>
    (length_encNat_mono (natSweepList_mem_lt C k hv).le).trans hn
  have hcount : rows.length ≤ 3 * live.length := by
    simpa only [rows, table, List.length_map] using depthRoundRequestStream_circuit_length_le D scale table
  have hm := (length_encList_le depthRouteEntryEncoding rows hrows).trans
    (Nat.mul_le_mul_right _ hcount)
  have hl := length_encList_le encNat live haddr
  have hwn : (encNat (width + 1)).length ≤ W + 1 :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width + 1))).trans (Nat.succ_le_succ hw)
  have hmap : table.map Prod.fst = live := by simp [table, List.map_map, Function.comp_def]
  change (depthRoundEncoding (width + 1, table.map Prod.fst, rows)).length ≤ _
  rw [hmap]
  simp only [depthRoundEncoding, length_encPair]
  rw [show 2 * (6 * W + 5) + 1 = 12 * W + 11 by omega] at hm
  omega

theorem depthRoundAssembleEncoding_circuit_length_le (D : StrongRecursiveData) (scale width k j W : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hw : width ≤ W) (hj : (encNat j).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let table := live.map fun v => (v, natDepthRelax C j v)
    (depthAssembleEncoding (depthRoundAssembleInput
      (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table)))).length ≤
      2 * W + 4 + 2 * (live.length * (2 * W + 1)) + 3 * live.length * (6 * W + 3) := by
  intro C live table
  let q := depthRoundAssembleInput (depthRoundFromTable (eccSparseNodeArgs D) (width + 1, scale, table))
  have hp := depthRoundAssembleInput_circuit_perm D scale width k j hclock hn
  have haddr : ∀ v ∈ live, (encNat v).length ≤ W := fun v hv =>
    (length_encNat_mono (natSweepList_mem_lt C _ hv).le).trans (hn.trans hw)
  have hrows : ∀ r ∈ q.2.2, (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp (hp.mem_iff.mp hr)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    have ha := haddr v hv
    have hd : (encNat (natDepthRelax (spielmanSystematicCircuit D scale) j a)).length ≤ W :=
      (length_encNat_mono (natDepthRelax_le_rounds C j a)).trans hj
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have hcount : q.2.2.length ≤ 3 * live.length := by
    have h := depthRoundAssembleInput_circuit_length_le D scale width k j hclock hn
    change ((table.map Prod.fst).map depthSeed ++ q.2.2.map depthSuccessor).length ≤ _ at h
    simp only [List.length_append, List.length_map] at h
    exact (Nat.le_add_left _ _).trans h
  have hm := (length_encList_le depthRouteResultEncoding q.2.2 hrows).trans
    (Nat.mul_le_mul_right _ hcount)
  have hl := length_encList_le encNat live haddr
  have hwn : (encNat (width + 1)).length ≤ W + 1 :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width + 1))).trans (Nat.succ_le_succ hw)
  have hmap : table.map Prod.fst = live := by simp [table, List.map_map, Function.comp_def]
  change (depthAssembleEncoding (width + 1, table.map Prod.fst, q.2.2)).length ≤ _
  rw [hmap]
  simp only [depthAssembleEncoding, length_encPair]
  rw [show 2 * (3 * W + 1) + 1 = 6 * W + 3 by omega] at hm
  change (encList depthRouteResultEncoding q.2.2).length ≤ _ at hm
  omega

def circuitDepthRelaxStepBound (n W g a b d e : ℕ) : ℕ :=
      5 * (4 * W + 5 + n * (6 * W + 3)) +
      (2 * W + 2 + n * (6 * W + 3) + (n + 1) * (4 * W + 2) ^ g) +
      (4 * (2 * W + 4 + 2 * (n * (2 * W + 1)) + 3 * n * (12 * W + 11)) +
        35 * ((3 * n + 1) * (4 * (6 * W + 5) + 5) ^ max (max a 1 + 1) (max b 1)) +
        ((2 * W + 4 + 2 * (n * (2 * W + 1)) + 3 * n * (6 * W + 3)) +
          10 * ((3 * n + 1) * (4 * (3 * W + 1) + 5) ^ (max d 1 + 1)) +
          ((3 * n + 2) * (12 * W + 8 + (3 * W + 4) ^ e) + 4)))

theorem frontierDepthRelaxStepBudget_circuit_le (D : StrongRecursiveData) (scale width k j W g a b d e : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hw : width ≤ W) (hs : (encNat scale).length ≤ W) (hj : j < k + 1)
    (hd : (encNat (k + 1)).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let live := natSweepList C (k + 1)
    let table := live.map fun v => (v, natDepthRelax C j v)
    let n := live.length
    frontierDepthRelaxStepBudget encNat (eccSparseNodeArgs D) g a b d e (width + 1, scale, table) ≤
      circuitDepthRelaxStepBound n W g a b d e := by
  intro C live table n
  have hj' := (length_encNat_mono hj.le).trans hd
  have hnext := (length_encNat_mono (Nat.succ_le_iff.mpr hj)).trans hd
  have hstate := frontierDepthAfterSweep_round_length_le D scale width k j W hclock hn hj.le hw hs hd
  dsimp only at hstate
  rw [frontierDepthAfterSweep_round_circuit D scale width k j hclock hn] at hstate
  have hrequest := depthRoundRequestBudget_circuit_le C scale (k + 1) j W g (hn.trans hw) hs hj'
  have hin := depthRoundFromTable_circuit_length_le D scale width (k + 1) j W (hn.trans hw) hw hj'
  have hfetch := depthRoundFetchBudget_circuit_le D scale width k j W a b hclock hn hw hj'
  have hassemble := depthRoundAssembleEncoding_circuit_length_le D scale width k j W hclock hn hw hj'
  have hsort := depthRoundAssembleSort_circuit_le D scale width k j W d hclock hn hw hnext
  have hreduce := depthRoundReduce_circuit_le D scale width k j W e hclock hn hw hnext
  unfold frontierDepthRelaxStepBudget frontierDepthRoundBudget depthAssembleBudget circuitDepthRelaxStepBound
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.mul_le_mul_left 5 hstate) hrequest
  · apply Nat.add_le_add
    · exact Nat.add_le_add (Nat.mul_le_mul_left 4 hin) hfetch
    · simpa only [Nat.add_assoc] using
        Nat.add_le_add (Nat.add_le_add hassemble hsort) hreduce

theorem frontierDepthRelaxLoopBudget_circuit_le (D : StrongRecursiveData) (scale width k W g a b d e : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hn : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width)
    (hw : width ≤ W) (hs : (encNat scale).length ≤ W) (hd : (encNat (k + 1)).length ≤ W) :
    let C := spielmanSystematicCircuit D scale
    let n := (natSweepList C (k + 1)).length
    let args := eccSparseNodeArgs D
    let p := frontierDepthAfterSweepInput args (((scale, width), natOutputList C), k + 1)
    let S := 4 * W + 5 + n * (6 * W + 3)
    let R := circuitDepthRelaxStepBound n W g a b d e
    clockedLoopBudget (depthRelaxEncoding encNat) (frontierDepthRelaxStep args)
      (frontierDepthRelaxStepBudget encNat args g a b d e) p ≤
      (clockedLoopEncoding (depthRelaxEncoding encNat) p).length +
        (k + 1) * (6 * S + 2 * R + 3) + S + 1 := by
  intro C n args p S R
  apply clockedLoopBudget_le _ _ _ p S R
  · intro j hj
    exact frontierDepthAfterSweep_round_length_le D scale width k j W hclock hn hj hw hs hd
  · intro j hj
    change frontierDepthRelaxStepBudget encNat args g a b d e (frontierDepthRelaxLoop args (p.1, j)) ≤ R
    have h := frontierDepthAfterSweep_round_circuit D scale width k j hclock hn
    change frontierDepthRelaxLoop args (p.1, j) = _ at h
    rw [h]
    exact frontierDepthRelaxStepBudget_circuit_le D scale width k j W g a b d e hclock hn hw hs hj hd

def circuitDepthAfterSweepBound (n scale width clock W c sd se g a b d e : ℕ) : ℕ :=
  let S := 4 * W + 5 + n * (6 * W + 3)
  let R := circuitDepthRelaxStepBound n W g a b d e
  2 * (c * ((clock + 1) * ((scale + 1) * (width + 1) ^ (max sd se + 2)))) +
    clock * (6 * S + 2 * R + 4) + 3 * S + 2

theorem circuitDepthAfterSweepBound_quasilinear (c sd se g a b d e : ℕ) :
    ∃ C E : ℕ, ∀ n scale width clock W : ℕ, width ≤ W → clock ≤ W →
      circuitDepthAfterSweepBound n scale width clock W c sd se g a b d e ≤
        (n + scale + 1) * (C * (W + 1) ^ E) := by
  let bound := fun n scale width clock W => circuitDepthAfterSweepBound n scale width clock W c sd se g a b d e
  have hpoly : PolyBounded (fun W => W) (fun W => bound 1 1 W W W) := by
    unfold bound circuitDepthAfterSweepBound circuitDepthRelaxStepBound
    dsimp only
    repeat' first
    | exact PolyBounded.self
    | exact PolyBounded.const _
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.pow
  obtain ⟨C, E, h⟩ := hpoly.exists_le
  refine ⟨C, E, fun n scale width clock W hw hc => ?_⟩
  calc
    _ ≤ bound n scale W W W := by
      unfold bound circuitDepthAfterSweepBound
      dsimp only
      gcongr
    _ ≤ (n + scale + 1) * bound 1 1 W W W := by
      unfold bound circuitDepthAfterSweepBound circuitDepthRelaxStepBound
      dsimp only
      ring_nf
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (h W)

theorem frontierDepthAfterSweepBudget_dyadic_le (D : StrongRecursiveData) (sd se g a b d e : ℕ) :
    ∃ c : ℕ, ∀ j width k W : ℕ,
      let scale := 2 ^ j
      let C := spielmanSystematicCircuit D scale
      let n := (natSweepList C (k + 1)).length
      circuitDepth C ≤ k + 1 → (encNat C.nNodes).length ≤ width → width ≤ W →
      (encNat scale).length ≤ W → (encNat (k + 1)).length ≤ W →
      frontierDepthAfterSweepBudget encNat (eccSparseNodeArgs D) sd se g a b d e
        (((scale, width), natOutputList C), k + 1) ≤
        circuitDepthAfterSweepBound n scale width (k + 1) W c sd se g a b d e := by
  obtain ⟨c, h⟩ := eccLiveSweepLoopBudget_le D sd se
  refine ⟨c, fun j width k W => ?_⟩
  intro scale C n hclock hn hw hs hd
  let S := 4 * W + 5 + n * (6 * W + 3)
  let R := circuitDepthRelaxStepBound n W g a b d e
  let args := eccSparseNodeArgs D
  let x : LiveSweepInput ℕ × ℕ := (((scale, width), natOutputList C), k + 1)
  let p := frontierDepthAfterSweepInput args x
  have hl := h j width (k + 1) hn
  change liveSweepLoopBudget encNat args sd se x ≤
    c * ((k + 2) * ((scale + 1) * (width + 1) ^ (max sd se + 2))) at hl
  have hin : (liveSweepLoopEncoding encNat x).length ≤ liveSweepLoopBudget encNat args sd se x := by
    unfold liveSweepLoopBudget clockedLoopBudget
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hinit := frontierDepthAfterSweep_round_length_le D scale width k 0 W hclock hn (Nat.zero_le _) hw hs hd
  change (depthRelaxEncoding encNat p.1).length ≤ S at hinit
  have henc : (clockedLoopEncoding (depthRelaxEncoding encNat) p).length ≤ 2 * S + 1 + (k + 1) := by
    rw [clockedLoopEncoding, length_encPair, liveSweepClockEncoding_length]
    change 2 * (depthRelaxEncoding encNat p.1).length + 1 + (k + 1) ≤ _
    omega
  have hr := frontierDepthRelaxLoopBudget_circuit_le D scale width k W g a b d e hclock hn hw hs hd
  change clockedLoopBudget (depthRelaxEncoding encNat) (frontierDepthRelaxStep args)
    (frontierDepthRelaxStepBudget encNat args g a b d e) p ≤
      (clockedLoopEncoding (depthRelaxEncoding encNat) p).length +
        (k + 1) * (6 * S + 2 * R + 3) + S + 1 at hr
  unfold frontierDepthAfterSweepBudget
  change (liveSweepLoopEncoding encNat x).length + liveSweepLoopBudget encNat args sd se x +
    clockedLoopBudget (depthRelaxEncoding encNat) (frontierDepthRelaxStep args)
      (frontierDepthRelaxStepBudget encNat args g a b d e) p ≤ _
  have hround : (k + 1) * (6 * S + 2 * R + 4) = (k + 1) * (6 * S + 2 * R + 3) + (k + 1) := by ring
  change _ ≤ 2 * (c * ((k + 2) * ((scale + 1) * (width + 1) ^ (max sd se + 2)))) +
    (k + 1) * (6 * S + 2 * R + 4) + 3 * S + 2
  rw [hround]
  omega

theorem strongGateCircuitDimensions_le (F : StrongPaddedLayerSupply) :
    ∃ c e : ℕ, ∀ j rounds : ℕ,
      let D := strongRecursiveDataOfSupply F
      let scale := 2 ^ j
      let C := spielmanSystematicCircuit D scale
      (encNat C.nNodes).length ≤ c * (scale.size + 1) ^ e ∧
        (natSweepList C rounds).length ≤ c * (scale + 1) ∧
        (natOutputList C).length ≤ c * (scale + 1) := by
  let D := strongRecursiveDataOfSupply F
  obtain ⟨cw, e, hw⟩ := (computableInPolyTime_strongSystematicNodeCount F).polyBounded_length.exists_le
  obtain ⟨cn, hn⟩ := eccLiveSweepState_length_le D
  let co := 8 * D.n₀ + 1
  refine ⟨cw + cn + co, e, fun j rounds => ?_⟩
  dsimp only
  let scale := 2 ^ j
  let C := spielmanSystematicCircuit D scale
  have hnodes := hw scale
  rw [strongSystematicNodeCount_eq F (Nat.two_pow_pos j), length_encNat_eq_size scale] at hnodes
  have hlist := hn j (encNat C.nNodes).length rounds le_rfl
  change (eccLiveSweepState D scale (encNat C.nNodes).length rounds).2.length ≤ _ at hlist
  rw [eccLiveSweepState_addresses D scale (encNat C.nNodes).length rounds le_rfl] at hlist
  have ho : (natOutputList C).length = co * scale := by
    simp only [natOutputList, List.length_map, List.length_ofFn, C, scale, co, D,
      spielmanSystematicBlockLength_dyadic]
  refine ⟨hnodes.trans (Nat.mul_le_mul_right _ (by omega)),
    hlist.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  change (natOutputList C).length ≤ (cw + cn + co) * (scale + 1)
  rw [ho]
  exact Nat.mul_le_mul (by omega) (Nat.le_succ _)

theorem length_encNat_mul_le_sum (a b : ℕ) :
    (encNat (a * b)).length ≤ (encNat a).length + (encNat b).length := by
  simp only [length_encNat_eq_size]
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem gateWriterAddressWidths_le (nodes live outputs scale W : ℕ)
    (hn : (encNat nodes).length ≤ W) (hl : (encNat live).length ≤ W)
    (ho : (encNat outputs).length ≤ W) (hs : (encNat scale).length ≤ W) :
    (encNat (nodes + 1)).length ≤ 2 * W + 8 ∧
    (encNat (scale + live + 4)).length ≤ 2 * W + 8 ∧
    (encNat (2 * nodes + 3 * live + 3)).length ≤ 2 * W + 8 ∧
    (encNat (2 * nodes + 3 * outputs + 3)).length ≤ 2 * W + 8 ∧
    packedOutputDepthWidth (nodes + 1) outputs ≤ 2 * W + 8 := by
  have h₁ : (encNat 1).length = 1 := rfl
  have h₂ : (encNat 2).length = 2 := rfl
  have h₃ : (encNat 3).length = 2 := rfl
  have h₄ : (encNat 4).length = 3 := rfl
  have hn₁ := length_encNat_add_le_sum nodes 1
  have hs₄ := length_encNat_add_le_sum (scale + live) 4
  have hsl := length_encNat_add_le_sum scale live
  have hcap (m : ℕ) (hm : (encNat m).length ≤ W) :
      (encNat (2 * nodes + 3 * m + 3)).length ≤ 2 * W + 8 := by
    have hn₂ := length_encNat_mul_le_sum 2 nodes
    have hm₃ := length_encNat_mul_le_sum 3 m
    have hsum := length_encNat_add_le_sum (2 * nodes) (3 * m)
    have hlast := length_encNat_add_le_sum (2 * nodes + 3 * m) 3
    omega
  refine ⟨by omega, by omega, hcap live hl, hcap outputs ho, ?_⟩
  have ho₃ := length_encNat_add_le_sum outputs 3
  have hp := length_encNat_mul_le_sum (outputs + 3) (nodes + 1)
  have hlast := length_encNat_add_le_sum ((outputs + 3) * (nodes + 1)) 1
  unfold packedOutputDepthWidth
  omega

theorem strongGateCircuitBudgetWidths_le (F : StrongPaddedLayerSupply) :
    ∃ c e : ℕ, ∀ j : ℕ,
      let D := strongRecursiveDataOfSupply F
      let scale := 2 ^ j
      let C := spielmanSystematicCircuit D scale
      let clock := eccLiveSweepClock D scale
      let n := (natSweepList C clock).length
      let m := (natOutputList C).length
      let W := c * (scale.size + 1) ^ e
      (encNat scale).length ≤ W ∧ clock ≤ W ∧ (encNat clock).length ≤ W ∧
      (encNat n).length ≤ W ∧ (encNat m).length ≤ W ∧
      (encNat (C.nNodes + 1)).length ≤ W ∧ (encNat (scale + n + 4)).length ≤ W ∧
      (encNat (2 * C.nNodes + 3 * n + 3)).length ≤ W ∧
      (encNat (2 * C.nNodes + 3 * m + 3)).length ≤ W ∧
      packedOutputDepthWidth (C.nNodes + 1) m ≤ W := by
  obtain ⟨c, e, h⟩ := strongGateCircuitDimensions_le F
  let D := strongRecursiveDataOfSupply F
  let K := spielmanLevelDepth D + circuitDepth D.base + 1
  let A := c + (encNat c).length + K + 3
  refine ⟨2 * A + 8, max e 1, fun j => ?_⟩
  intro D' scale C clock n m W
  let P := (scale.size + 1) ^ max e 1
  let Q := A * P
  have hP : scale.size + 1 ≤ P := Nat.le_self_pow (by omega) _
  have hP' : 1 ≤ P := (show 1 ≤ scale.size + 1 by omega).trans hP
  obtain ⟨hw, hn, hm⟩ := h j clock
  have hnode : (encNat C.nNodes).length ≤ Q := by
    exact hw.trans (Nat.mul_le_mul (by dsimp [A]; omega)
      (Nat.pow_le_pow_right (Nat.succ_pos scale.size) (le_max_left _ _)))
  have hscale : (encNat scale).length ≤ Q := by
    rw [length_encNat_eq_size]
    exact (Nat.le_succ _).trans (hP.trans (Nat.le_mul_of_pos_left _ (by dsimp [A]; omega)))
  have hclock : clock ≤ Q := by
    have hc : clock ≤ K * (scale.size + 1) := by
      change eccLiveSweepClock D scale ≤ _
      unfold eccLiveSweepClock K
      nlinarith
    exact hc.trans (Nat.mul_le_mul (by dsimp [A]; omega) hP)
  have hclockBits : (encNat clock).length ≤ Q :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := clock))).trans hclock
  have hlist (l : ℕ) (hl : l ≤ c * (scale + 1)) : (encNat l).length ≤ Q := by
    have h₁ := length_encNat_mul_le_sum c (scale + 1)
    have h₂ := length_encNat_add_le_sum scale 1
    have h₃ : (encNat 1).length = 1 := rfl
    have hb := (length_encNat_mono hl).trans h₁
    rw [length_encNat_eq_size scale] at h₂
    have hbase : (encNat c).length + 2 ≤ ((encNat c).length + 2) * P :=
      Nat.le_mul_of_pos_right _ hP'
    change (encNat l).length ≤ A * P
    have hsum : (encNat c).length + 2 + P ≤ A * P := by
      calc
        _ ≤ ((encNat c).length + 2) * P + P := Nat.add_le_add_right hbase _
        _ = ((encNat c).length + 3) * P := by ring
        _ ≤ A * P := Nat.mul_le_mul_right P (by change _ ≤ c + (encNat c).length + K + 3; omega)
    omega
  have hnl := hlist n hn
  have hml := hlist m hm
  have hW : 2 * Q + 8 ≤ W := by
    change 2 * (A * P) + 8 ≤ (2 * A + 8) * P
    calc
      _ ≤ 2 * (A * P) + 8 * P := Nat.add_le_add_left (Nat.le_mul_of_pos_right 8 hP') _
      _ = _ := by ring
  have hQ : Q ≤ W := (show Q ≤ 2 * Q + 8 by omega).trans hW
  obtain ⟨hN, hPos, hLive, hOut, hPacked⟩ := gateWriterAddressWidths_le C.nNodes n m scale Q
    hnode hnl hml hscale
  exact ⟨hscale.trans hQ, hclock.trans hQ, hclockBits.trans hQ, hnl.trans hQ, hml.trans hQ,
    hN.trans hW, hPos.trans hW, hLive.trans hW, hOut.trans hW, hPacked.trans hW⟩

theorem scaleWidthBudget_le (rowCoeff costCoeff costDegree widthCoeff widthDegree : ℕ) :
    ∃ K D : ℕ, ∀ scale rows width : ℕ,
      rows ≤ rowCoeff * (scale + 1) → width ≤ widthCoeff * (scale.size + 1) ^ widthDegree →
      rows * (costCoeff * (width + 1) ^ costDegree) ≤ K * ((scale + 1) * (scale.size + 1) ^ D) := by
  have hpoly : PolyBounded (fun z => z)
      (fun z => costCoeff * (widthCoeff * (z + 1) ^ widthDegree + 1) ^ costDegree) := by
    repeat' first
    | exact PolyBounded.self
    | exact PolyBounded.const _
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.pow
  obtain ⟨k, d, h⟩ := hpoly.exists_le
  refine ⟨rowCoeff * k, d, fun scale rows width hrows hw => ?_⟩
  have hp : costCoeff * (width + 1) ^ costDegree ≤
      costCoeff * (widthCoeff * (scale.size + 1) ^ widthDegree + 1) ^ costDegree :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hw) _)
  calc
    _ ≤ (rowCoeff * (scale + 1)) * (k * (scale.size + 1) ^ d) :=
      Nat.mul_le_mul hrows (hp.trans (h scale.size))
    _ = _ := by ring

abbrev SweptGateProgramInput (σ : Type) := ℕ × (LiveSweepInput σ × ℕ)

abbrev sweptGateProgramInputEncoding (enc : σ ↪ List Bool) :=
  encPair encNat (liveSweepLoopEncoding enc)

/-- Compute the initial sweep input from a dyadic scale in unary. -/
noncomputable def strongSweptGateProgramInput (F : StrongPaddedLayerSupply) (a : ℕ) :
    SweptGateProgramInput ℕ :=
  let D := strongRecursiveDataOfSupply F
  let n := strongSystematicNodeCount F a
  (n, (((a, n.size), strongSystematicOutputList F (a, (8 * D.n₀ + 1) * a)),
    eccLiveSweepClock D a))

theorem computableInO_strongSweptGateProgramInput (F : StrongPaddedLayerSupply) :
    ∃ T S d, let size := fun a : ℕ => (encNat a).length
      let count := fun a => (8 * (strongRecursiveDataOfSupply F).n₀ + 1) * a
      let width := fun a => (encPair encNat encNat (a, count a)).length
      let cost := fun B a => a + count a + B a + (count a + 1) * (width a + 1) ^ d + width a + 1
      PolyBounded size T ∧ PolyBounded size S ∧
        ComputableInO (strongSweptGateProgramInput F) encUnary
          (sweptGateProgramInputEncoding encNat) (cost T) (cost S) := by
  let D := strongRecursiveDataOfSupply F
  let k := 8 * D.n₀ + 1
  have ha := ComputableInO.unaryToNat
  have hclock : ComputableInDegree (fun n : ℕ => n) encUnary liveSweepClockEncoding 1 1 :=
    .of_transducer gateProgramClockT fun n => by
      rw [liveSweepClockEncoding_bits, gateProgramClockT_run, encUnary_apply, List.length_replicate]
  let state := encPair encNat encNat
  let E := encPair state liveSweepClockEncoding
  obtain ⟨c, d, hs⟩ := computableInTimeAndSpace_systematicOutputStream F
  let cost := fun p : (ℕ × ℕ) × ℕ =>
    (E p).length + (p.2 + 1) * ((state (p.1.1, p.1.2 + p.2)).length + 1) ^ d + 1
  have hstream : ComputableInO
      (fun p : (ℕ × ℕ) × ℕ => (List.range p.2).map fun j =>
        strongSystematicOutputAddress F (p.1.1, p.1.2 + j)) E (encList encNat) cost cost := by
    refine ComputableInO.of_bounds hs c (fun _ => ?_) (fun p => ?_) (fun p => ?_)
    · exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    · apply Nat.mul_le_mul_left
      let z := ((state (p.1.1, p.1.2 + p.2)).length + 1) ^ d
      change z + 1 ≤ (E p).length + (p.2 + 1) * z + 1 + 1
      have hz : z ≤ (p.2 + 1) * z := Nat.le_mul_of_pos_left z (Nat.succ_pos p.2)
      omega
    · exact (hs.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hcount := hclock.inO_one.comp_linear (computableInO_eccUnaryMul k)
  have hinput := (ha.prod (ComputableInO.const (encIn := encUnary) (encMid := encNat) 0)).prod hcount
  have ho := (hstream.comp' hinput).of_enc_eq
    (encC := encList encNat) (g := fun a => strongSystematicOutputList F (a, k * a)) fun a => by
      simp only [strongSystematicOutputList, Function.comp_apply, Nat.zero_add]
  have hmeta := (computableInPolyTime_strongSystematicNodeCount F).prod
    (computableInPolyTime_eccCoreAddressSize.comp (computableInPolyTime_strongSystematicNodeCount F))
  obtain ⟨T, S, hT, hS, hm⟩ := hmeta.exists_computableInO
  have hfields := hm.comp' ha
  have hc := (hclock.inO_one.comp_linear (computableInO_eccLiveSweepClock D)).comp_linear ha
  have h := hfields.fst'.prod (((ha.prod hfields.snd').prod ho).prod hc)
  refine ⟨T, S, d, hT, hS, h.mono 10 (fun a => ?_) (fun a => ?_)⟩
  all_goals
    simp only [cost, E, state, length_encPair, length_encNat_eq_size, encUnary_apply,
      List.length_replicate, liveSweepClockEncoding_length, Nat.zero_add, Function.comp_apply,
      k, D, Nat.size_zero]
    omega

theorem strongSweepSeedBudget_le (k d c e : ℕ) (a : ℕ) :
    let width := (encPair encNat encNat (a, k * a)).length
    a + k * a + c * (a.size + 1) ^ e +
        (k * a + 1) * (width + 1) ^ d + width + 1 ≤
      (1 + k + c + (k + 1) * (k.size + 4) ^ d + (k.size + 4)) *
        ((a + 1) * (a.size + 1) ^ max (max d e) 1) := by
  intro width
  have hmulSize : (k * a).size ≤ k.size + a.size := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self k) (Nat.lt_size_self a)
  have hw : width + 1 ≤ (k.size + 4) * (a.size + 1) := by
    simp only [width, length_encPair, length_encNat_eq_size]
    nlinarith
  let E := max (max d e) 1
  let Q := (a + 1) * (a.size + 1) ^ E
  have hpow (r : ℕ) (hr : r ≤ E) : (a.size + 1) ^ r ≤ Q :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) hr).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos a))
  have ha : a ≤ Q := by
    exact (Nat.le_succ a).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have hcount : k * a + 1 ≤ (k + 1) * (a + 1) := by nlinarith
  have hg : (k * a + 1) * (width + 1) ^ d ≤ (k + 1) * (k.size + 4) ^ d * Q := by
    have hp := Nat.pow_le_pow_left hw d
    rw [mul_pow] at hp
    refine (Nat.mul_le_mul hcount hp).trans ?_
    calc
      _ = ((k + 1) * (k.size + 4) ^ d * (a + 1)) * (a.size + 1) ^ d := by ring
      _ ≤ ((k + 1) * (k.size + 4) ^ d * (a + 1)) * (a.size + 1) ^ E :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos a.size) (by omega))
      _ = _ := by dsimp [Q]; ring
  have hmeta := Nat.mul_le_mul_left c (hpow e (by omega))
  have hwidth := hw.trans (Nat.mul_le_mul_left (k.size + 4) (by simpa using hpow 1 (by omega)))
  have hlinear := Nat.mul_le_mul_left k ha
  change _ ≤ _ * Q
  calc
    _ = a + k * a + c * (a.size + 1) ^ e + (k * a + 1) * (width + 1) ^ d + (width + 1) := by
      ac_rfl
    _ ≤ Q + k * Q + c * Q + (k + 1) * (k.size + 4) ^ d * Q + (k.size + 4) * Q :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hlinear) hmeta) hg) hwidth
    _ = _ := by ring

theorem computableInO_strongSweptGateProgramInput_quasilinear (F : StrongPaddedLayerSupply) :
    ∃ e : ℕ, let B := fun a : ℕ => (a + 1) * (a.size + 1) ^ e
      ComputableInO (strongSweptGateProgramInput F) encUnary
        (sweptGateProgramInputEncoding encNat) B B := by
  obtain ⟨T, S, d, hT, hS, h⟩ := computableInO_strongSweptGateProgramInput F
  obtain ⟨ct, et, ht⟩ := hT.exists_le
  obtain ⟨cs, es, hs⟩ := hS.exists_le
  let k := 8 * (strongRecursiveDataOfSupply F).n₀ + 1
  let c := ct + cs
  let e := max et es
  let C := 1 + k + c + (k + 1) * (k.size + 4) ^ d + (k.size + 4)
  have hboth (a : ℕ) : T a ≤ c * (a.size + 1) ^ e ∧ S a ≤ c * (a.size + 1) ^ e := by
    refine ⟨(ht a).trans ?_, (hs a).trans ?_⟩ <;> rw [length_encNat_eq_size]
    · exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    · exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  refine ⟨max (max d e) 1, h.mono C (fun a => ?_) (fun a => ?_)⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (hboth a).1 _) _) _) _).trans
      ((strongSweepSeedBudget_le k d c e a).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (hboth a).2 _) _) _) _).trans
      ((strongSweepSeedBudget_le k d c e a).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

theorem strongSweptGateProgramInput_dyadic_eq (F : StrongPaddedLayerSupply) (j : ℕ) :
    let D := strongRecursiveDataOfSupply F
    let scale := 2 ^ j
    let C := spielmanSystematicCircuit D scale
    strongSweptGateProgramInput F scale =
      (C.nNodes, (((scale, (encNat C.nNodes).length), natOutputList C), eccLiveSweepClock D scale)) := by
  simp only [strongSweptGateProgramInput, strongSystematicNodeCount_eq F (Nat.two_pow_pos j),
    strongSystematicOutputList_dyadic_eq, length_encNat_eq_size]

def sweepGateProgramData (args : σ × ℕ → List ℕ) (p : SweptGateProgramInput σ) :
    GateProgramData σ :=
  (p.1, (frontierDepthAfterSweep args p.2).2.2, p.2.1.1.1, p.2.1.2)

theorem sweepGateProgramData_circuit (D : StrongRecursiveData) (scale width k : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    sweepGateProgramData (eccSparseNodeArgs D) (C.nNodes, (((scale, width), natOutputList C), k + 1)) =
      (C.nNodes, (natSweepList C (k + 1)).map (fun v => (v, natDepthRelax C (k + 1) v)),
        scale, natOutputList C) := by
  dsimp only
  unfold sweepGateProgramData
  dsimp only
  rw [frontierDepthAfterSweep_circuit D scale width k hclock hw]

theorem strongSweepGateProgramData_dyadic_eq (F : StrongPaddedLayerSupply) (j : ℕ) :
    let D := strongRecursiveDataOfSupply F
    let scale := 2 ^ j
    let C := spielmanSystematicCircuit D scale
    let clock := eccLiveSweepClock D scale
    sweepGateProgramData (eccSparseNodeArgs D) (strongSweptGateProgramInput F scale) =
      (C.nNodes, (natSweepList C clock).map (fun v => (v, natDepthRelax C clock v)),
        scale, natOutputList C) := by
  intro D scale C clock
  have hp : 0 < clock := by unfold clock eccLiveSweepClock; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hd := circuitDepth_le_eccLiveSweepClock D (Nat.two_pow_pos j)
  change circuitDepth C ≤ clock at hd
  rw [hk] at hd
  rw [strongSweptGateProgramInput_dyadic_eq]
  change sweepGateProgramData (eccSparseNodeArgs D) (C.nNodes,
    (((scale, (encNat C.nNodes).length), natOutputList C), clock)) = _
  rw [hk]
  exact sweepGateProgramData_circuit D scale (encNat C.nNodes).length k hd le_rfl

theorem computableInO_sweepGateProgramData {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ}
    (hargs : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ sd se g a b d e : ℕ,
      let cost := fun p => (sweptGateProgramInputEncoding enc p).length +
        frontierDepthAfterSweepBudget enc args sd se g a b d e p.2
      ComputableInO (sweepGateProgramData args) (sweptGateProgramInputEncoding enc)
        (gateProgramDataEncoding enc) cost cost := by
  obtain ⟨sd, se, g, a, b, d, e, hsweep⟩ := computableInO_frontierDepthAfterSweep hargs
  let R := liveSweepLoopEncoding enc
  have hn := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have h := hn.prod ((hsweep.snd'.snd'.comp' hr).prod
    (hr.fst'.fst'.fst'.prod hr.fst'.snd'))
  refine ⟨sd, se, g, a, b, d, e, h.mono 4 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [sweptGateProgramInputEncoding, R]; omega

theorem strongSweptGateDepthBudget_quasilinear (F : StrongPaddedLayerSupply) (sd se g a b d e : ℕ) :
    ∃ c degree : ℕ, ∀ j : ℕ,
      let scale := 2 ^ j
      let p := strongSweptGateProgramInput F scale
      (sweptGateProgramInputEncoding encNat p).length +
        frontierDepthAfterSweepBudget encNat (eccSparseNodeArgs (strongRecursiveDataOfSupply F)) sd se g a b d e p.2 ≤
      c * ((scale + 1) * (scale.size + 1) ^ degree) := by
  let D := strongRecursiveDataOfSupply F
  obtain ⟨c, hc⟩ := frontierDepthAfterSweepBudget_dyadic_le D sd se g a b d e
  obtain ⟨rows, _, hrows⟩ := strongGateCircuitDimensions_le F
  obtain ⟨widthCoeff, widthDegree, hwidth⟩ := strongGateCircuitBudgetWidths_le F
  obtain ⟨C, E, hbudget⟩ := circuitDepthAfterSweepBound_quasilinear c sd se g a b d e
  obtain ⟨K, H, hscale⟩ := scaleWidthBudget_le (rows + 1) C E widthCoeff widthDegree
  obtain ⟨K', H', hscale'⟩ := scaleWidthBudget_le 1 2 1 widthCoeff widthDegree
  let degree := max H H'
  refine ⟨2 * K + K', degree, fun j => ?_⟩
  intro scale p
  let Ckt := spielmanSystematicCircuit D scale
  let clock := eccLiveSweepClock D scale
  let width := (encNat Ckt.nNodes).length
  let n := (natSweepList Ckt clock).length
  let W := widthCoeff * (scale.size + 1) ^ widthDegree
  let q : LiveSweepInput ℕ × ℕ := (((scale, width), natOutputList Ckt), clock)
  let B := frontierDepthAfterSweepBudget encNat (eccSparseNodeArgs D) sd se g a b d e
  obtain ⟨hs, hclock, hcBits, _, _, hn, _, _, _, _⟩ := hwidth j
  have hb : width ≤ W := (length_encNat_mono (Nat.le_succ _)).trans hn
  have hp : 0 < clock := by unfold clock eccLiveSweepClock; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hd : circuitDepth Ckt ≤ clock := circuitDepth_le_eccLiveSweepClock D (Nat.two_pow_pos j)
  have hcost : B q ≤ circuitDepthAfterSweepBound n scale width clock W c sd se g a b d e := by
    have hh := hc j width k W
    dsimp only at hh
    have hk' : clock = k + 1 := hk
    rw [← hk'] at hh
    exact hh hd le_rfl hb hs hcBits
  have hcount : n ≤ rows * (scale + 1) := (hrows j clock).2.1
  have hsum : n + scale + 1 ≤ (rows + 1) * (scale + 1) := by
    calc
      _ ≤ rows * (scale + 1) + scale + 1 := Nat.add_le_add_right (Nat.add_le_add_right hcount _) _
      _ = _ := by ring
  have hv := hcost.trans ((hbudget n scale width clock W hb hclock).trans (hscale scale _ W hsum le_rfl))
  have hb' := hscale' scale 1 W (by simp) le_rfl
  simp only [Nat.one_mul, pow_one] at hb'
  have hinc (l : ℕ) (hl : l ≤ degree) :
      (scale + 1) * (scale.size + 1) ^ l ≤ (scale + 1) * (scale.size + 1) ^ degree :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos scale.size) hl)
  have hpEq : p = (Ckt.nNodes, q) := strongSweptGateProgramInput_dyadic_eq F j
  rw [hpEq]
  change (sweptGateProgramInputEncoding encNat (Ckt.nNodes, q)).length + B q ≤ _
  have hin : (liveSweepLoopEncoding encNat q).length ≤ B q := by
    unfold B frontierDepthAfterSweepBudget
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  simp only [sweptGateProgramInputEncoding, length_encPair]
  have hB := hv.trans (Nat.mul_le_mul_left K (hinc H (le_max_left _ _)))
  have hW := hb'.trans (Nat.mul_le_mul_left K' (hinc H' (le_max_right _ _)))
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem strongSweptGateWriterBudget_quasilinear (F : StrongPaddedLayerSupply)
    (a b c d e f g seed finish l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ : ℕ)
    (cost : (ℕ × ℕ × ℕ) → ℕ)
    (hpoly : PolyBounded (fun p => (encPair encNat (encPair encNat encNat) p).length) cost) :
    ∃ K H : ℕ, ∀ j : ℕ,
      let D := strongRecursiveDataOfSupply F
      let scale := 2 ^ j
      let lookup := eccSystematicDescriptor D.n₀ (eccRecursiveNodeDescriptor D)
      let p := sweepGateProgramData (eccSparseNodeArgs D) (strongSweptGateProgramInput F scale)
      prepareGateProgramDataBudget encNat cost a b c d e f g p +
        gateProgramRunBudget encNat lookup (gateDepthLayerBudget encNat lookup l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀)
          seed finish (prepareGateProgramData p) ≤
        K * ((scale + 1) * (scale.size + 1) ^ H) := by
  let D := strongRecursiveDataOfSupply F
  let L := max (max l₁ 1) (max (max 1 (max l₂ l₃))
    (max (max l₆ 1) (max (max (max l₄ 1 + 1) (max l₅ 1))
      (max (max 1 (max l₇ l₈)) (max (max l₉ 1 + 1) (max l₁₀ 1))))))
  obtain ⟨ct, et, hcost⟩ := hpoly.exists_le
  obtain ⟨cr, er, hrun⟩ := circuitGateProgramRunBound_quasilinear L seed finish
  obtain ⟨cp, ep, hprep⟩ := circuitGateProgramPrepareBound_quasilinear a b c d e f g ct et
  obtain ⟨rows, _, hrows⟩ := strongGateCircuitDimensions_le F
  obtain ⟨widthCoeff, widthDegree, hwidth⟩ := strongGateCircuitBudgetWidths_le F
  obtain ⟨Kr, Hr, hr⟩ := scaleWidthBudget_le (2 * rows + 1) cr er widthCoeff widthDegree
  obtain ⟨Kp, Hp, hp⟩ := scaleWidthBudget_le (2 * rows + 1) cp ep widthCoeff widthDegree
  let H := max Hr Hp
  refine ⟨Kp + Kr, H, fun j => ?_⟩
  intro D' scale lookup p
  let C := spielmanSystematicCircuit D scale
  let clock := eccLiveSweepClock D scale
  let live := natSweepList C clock
  let n := live.length
  let m := spielmanSystematicBlockLength D scale
  let W := widthCoeff * (scale.size + 1) ^ widthDegree
  have hpEq := strongSweepGateProgramData_dyadic_eq F j
  change p = (C.nNodes, live.map (fun v => (v, natDepthRelax C clock v)), scale, natOutputList C) at hpEq
  rw [hpEq]
  obtain ⟨hs, hclock, hclockBits, hn, hm, hN, hPos, hLive, hOut, hPacked⟩ := hwidth j
  have hnodes : (encNat C.nNodes).length ≤ W := (length_encNat_mono (Nat.le_succ _)).trans hN
  have hdepth : circuitDepth C ≤ clock := circuitDepth_le_eccLiveSweepClock D (Nat.two_pow_pos j)
  have hpos : 0 < clock := by unfold clock eccLiveSweepClock; omega
  have hmEq : (natOutputList C).length = m := by simp [natOutputList, m]
  change (encNat (natOutputList C).length).length ≤ W at hm
  change (encNat (2 * C.nNodes + 3 * (natOutputList C).length + 3)).length ≤ W at hOut
  rw [hmEq] at hm hOut
  obtain ⟨_, hnl, hml⟩ := hrows j clock
  change (natOutputList C).length ≤ rows * (scale + 1) at hml
  rw [hmEq] at hml
  have hcount : n + m + 1 ≤ (2 * rows + 1) * (scale + 1) := by
    change n ≤ rows * (scale + 1) at hnl
    have hm' : m ≤ rows * (scale + 1) := hml
    calc
      _ ≤ rows * (scale + 1) + rows * (scale + 1) + (scale + 1) :=
        Nat.add_le_add (Nat.add_le_add hnl hm') (Nat.succ_le_succ (Nat.zero_le scale))
      _ = _ := by ring
  have hR := gateProgramRunBudget_circuit_le encNat lookup l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀
    seed finish C hdepth hpos scale (eccSystematicDescriptor_eq D scale) W hnodes hs hclockBits hs hn hPos hLive hOut
  have hP := prepareGateProgramDataBudget_circuit_le C clock W a b c d e f g ct et scale encNat
    cost hcost hN hclockBits hm hs hn hPacked
  have hRun := hR.trans ((hrun n m W clock hclock).trans (hr scale _ W hcount le_rfl))
  have hPrep := hP.trans ((hprep n m W).trans (hp scale _ W hcount le_rfl))
  have hinc (l : ℕ) (hl : l ≤ H) :
      (scale + 1) * (scale.size + 1) ^ l ≤ (scale + 1) * (scale.size + 1) ^ H :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos scale.size) hl)
  rw [Nat.add_mul]
  exact Nat.add_le_add (hPrep.trans (Nat.mul_le_mul_left Kp (hinc Hp (le_max_right _ _))))
    (hRun.trans (Nat.mul_le_mul_left Kr (hinc Hr (le_max_left _ _))))

noncomputable def sweptGateProgram (args : σ × ℕ → List ℕ)
    (lookup : σ × ℕ → EccNodeDescriptor) (p : SweptGateProgramInput σ) :
    List LiveProgramRecord :=
  gateProgramFromData lookup (sweepGateProgramData args p)

theorem computableInO_sweptGateProgram {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ} {lookup : σ × ℕ → EccNodeDescriptor}
    (hargs : ComputableInPolyTime args (encPair enc encNat) (encList encNat))
    (hlookup : ComputableInPolyTime lookup (encPair enc encNat) eccNodeDescriptorEncoding) :
    ∃ T S a b c d e f g i j sd se u v w x y l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀,
      let countSize := fun p : ℕ × ℕ × ℕ => (encPair encNat (encPair encNat encNat) p).length
      let layer := gateDepthLayerBudget enc lookup l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀
      let cost := fun h p =>
        let q := sweepGateProgramData args p
        (sweptGateProgramInputEncoding enc p).length +
          frontierDepthAfterSweepBudget enc args sd se u v w x y p.2 +
          (prepareGateProgramDataBudget enc h a b c d e f g q +
            gateProgramRunBudget enc lookup layer i j (prepareGateProgramData q))
      PolyBounded countSize T ∧ PolyBounded countSize S ∧
        ComputableInO (sweptGateProgram args lookup) (sweptGateProgramInputEncoding enc)
          (encList liveProgramRecordEncoding) (cost T) (cost S) := by
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, hlayer⟩ :=
    computableInO_gateDepthLayerRecords hlookup
  obtain ⟨T, S, a, b, c, d, e, f, g, i, j, hT, hS, hrun⟩ :=
    computableInO_gateProgramFromData hlayer
  obtain ⟨sd, se, u, v, w, x, y, hsweep⟩ := computableInO_sweepGateProgramData hargs
  have h := hrun.comp' hsweep
  exact ⟨T, S, a, b, c, d, e, f, g, i, j, sd, se, u, v, w, x, y,
    l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, hT, hS,
    h.of_enc_eq (g := sweptGateProgram args lookup) (fun _ => rfl)⟩

noncomputable def explicitSweptGateProgram (a : ℕ) : List LiveProgramRecord :=
  sweptGateProgram (eccSparseNodeArgs explicitStrongRecursiveData)
    (eccSystematicDescriptor explicitStrongRecursiveData.n₀
      (eccRecursiveNodeDescriptor explicitStrongRecursiveData))
    (strongSweptGateProgramInput explicitStrongPaddedLayerSupply a)

theorem computableInO_explicitSweptGateProgram :
    ∃ T S K H, ComputableInO explicitSweptGateProgram encUnary (encList liveProgramRecordEncoding) T S ∧
      ∀ j : ℕ, let scale := 2 ^ j
        let B := K * ((scale + 1) * (scale.size + 1) ^ H)
        T scale ≤ B ∧ S scale ≤ B := by
  have hrecursive := computableInPolyTime_explicitRecursiveNodeDescriptor.snd'
  have hargs := computableInPolyTime_eccSparseNodeArgs_of_recursive explicitStrongRecursiveData
    (hrecursive.of_enc_eq fun p => by
      rcases p with ⟨k, v⟩
      rw [eccRecursiveNodeDescriptor_snd])
  obtain ⟨T, S, a, b, c, d, e, f, g, seed, finish, sd, se, u, v, w, x, y,
    l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, hT, hS, h⟩ :=
    computableInO_sweptGateProgram hargs
    computableInPolyTime_explicitSystematicDescriptor
  let F := explicitStrongPaddedLayerSupply
  obtain ⟨hi, hinput⟩ :=
    computableInO_strongSweptGateProgramInput_quasilinear explicitStrongPaddedLayerSupply
  obtain ⟨kd, hd, hdepth⟩ := strongSweptGateDepthBudget_quasilinear F sd se u v w x y
  obtain ⟨kt, ht, htime⟩ := strongSweptGateWriterBudget_quasilinear F
    a b c d e f g seed finish l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ T hT
  obtain ⟨ks, hs, hspace⟩ := strongSweptGateWriterBudget_quasilinear F
    a b c d e f g seed finish l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ S hS
  have hrun := h.comp' hinput
  let H := max (max hi hd) (max ht hs)
  refine ⟨_, _, 1 + kd + kt + ks, H, hrun, fun j => ?_⟩
  intro scale B
  let P := (scale + 1) * (scale.size + 1) ^ H
  have hinc (l : ℕ) (hl : l ≤ H) : (scale + 1) * (scale.size + 1) ^ l ≤ P :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos scale.size) hl)
  have hi' := hinc hi ((le_max_left _ _).trans (le_max_left _ _))
  have hd' := Nat.mul_le_mul_left kd (hinc hd ((le_max_right _ _).trans (le_max_left _ _)))
  have ht' := Nat.mul_le_mul_left kt (hinc ht ((le_max_left _ _).trans (le_max_right _ _)))
  have hs' := Nat.mul_le_mul_left ks (hinc hs ((le_max_right _ _).trans (le_max_right _ _)))
  have hx := (hdepth j).trans hd'
  have hy := (htime j).trans ht'
  have hz := (hspace j).trans hs'
  constructor
  · exact (Nat.add_le_add hi' (Nat.add_le_add hx hy)).trans (by
      change P + (kd * P + kt * P) ≤ (1 + kd + kt + ks) * P
      simp only [Nat.add_mul, Nat.one_mul]
      omega)
  · exact (Nat.add_le_add hi' (Nat.add_le_add hx hz)).trans (by
      change P + (kd * P + ks * P) ≤ (1 + kd + kt + ks) * P
      simp only [Nat.add_mul, Nat.one_mul]
      omega)

noncomputable def explicitFrontierProgramRecords (bits : List Bool) : List LiveProgramRecord :=
  match eccLiveProgramHeader? explicitStrongRecursiveData bits with
  | none => []
  | some p => explicitSweptGateProgram p.1

theorem computableInO_explicitFrontierProgramRecords :
    ∃ T S, ComputableInO explicitFrontierProgramRecords encBits
      (encList liveProgramRecordEncoding) T S := by
  obtain ⟨_, _, _, _, hrecords, _⟩ := computableInO_explicitSweptGateProgram
  have hheader := computableInO_eccLiveProgramHeader explicitStrongRecursiveData
  have hscale := ComputableInO.natToUnary.comp' (hheader.optionGetD (0, 0)).fst'
  have h := hheader.optionIsSome.ite (hrecords.comp' hscale) (ComputableInO.const [])
  refine ⟨_, _, h.of_enc_eq (g := explicitFrontierProgramRecords) fun bits => ?_⟩
  cases hh : eccLiveProgramHeader? explicitStrongRecursiveData bits <;>
    simp [explicitFrontierProgramRecords, hh]

theorem computableInO_explicitFrontierProgramRecords_quasilinear :
    ∃ H : ℕ, let B := fun bits : List Bool => (bits.length + 1) * ((bits.length + 1).log2 + 1) ^ H
      ComputableInO explicitFrontierProgramRecords encBits (encList liveProgramRecordEncoding) B B := by
  obtain ⟨T, S, K, H, hrecords, hbound⟩ := computableInO_explicitSweptGateProgram
  let D := explicitStrongRecursiveData
  let B := fun bits : List Bool => (bits.length + 1) * ((bits.length + 1).log2 + 1) ^ H
  let cap := K * 2 ^ H + 3
  have hheader := computableInO_eccLiveProgramHeader D
  have hscale := ComputableInO.natToUnary.comp' (hheader.optionGetD (0, 0)).fst'
  have h := hheader.optionIsSome.ite (hrecords.comp' hscale) (ComputableInO.const [])
  have hexact := h.of_enc_eq (encC := encList liveProgramRecordEncoding)
    (g := explicitFrontierProgramRecords) fun bits => by
      cases hh : eccLiveProgramHeader? D bits <;> simp [explicitFrontierProgramRecords, D, hh]
  have hbase (bits : List Bool) : bits.length + 1 ≤ B bits :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hvalid (bits : List Bool) (p : EccLiveProgramHeader) (hh : eccLiveProgramHeader? D bits = some p) :
      p.1 ≤ bits.length ∧ T p.1 ≤ (K * 2 ^ H) * B bits ∧ S p.1 ≤ (K * 2 ^ H) * B bits := by
    obtain ⟨hpos, hlen, _⟩ := eccLiveProgramHeader_bounds D hh
    obtain ⟨t, u, hdec, hfit, hp⟩ := (eccLiveProgramHeader?_some_iff D bits p).mp hh
    have hb := hbound (dyadicDimension u.length)
    change T (dyadicScale u.length) ≤ _ ∧ S (dyadicScale u.length) ≤ _ at hb
    have he : p.1 = dyadicScale u.length := congrArg Prod.fst hp
    have hsmall : p.1.size + 1 ≤ 2 * ((bits.length + 1).log2 + 1) := by
      have hlog : p.1.log2 ≤ (bits.length + 1).log2 := by
        simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (hlen.trans (Nat.le_succ _))
      rw [eccSize_eq_succ_log2 hpos.ne']
      omega
    have hprod : K * ((p.1 + 1) * (p.1.size + 1) ^ H) ≤ (K * 2 ^ H) * B bits := by
      have hpw := Nat.pow_le_pow_left hsmall H
      rw [mul_pow] at hpw
      calc
        _ ≤ K * ((bits.length + 1) * (2 ^ H * ((bits.length + 1).log2 + 1) ^ H)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ hlen) hpw)
        _ = _ := by unfold B; ring
    rw [he] at hprod
    refine ⟨hlen, ?_, ?_⟩
    · rw [he]; exact hb.1.trans hprod
    · rw [he]; exact hb.2.trans hprod
  refine ⟨H, hexact.mono cap (fun bits => ?_) (fun bits => ?_)⟩
  all_goals
    have hlin := hbase bits
    cases hh : eccLiveProgramHeader? D bits with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, encBits_apply]
      change _ ≤ cap * (B bits + 1)
      unfold cap
      rw [Nat.add_mul]
      omega
    | some p =>
      obtain ⟨hlen, ht, hs⟩ := hvalid bits p hh
      simp only [Option.isSome_some, Option.getD_some, ite_true]
      change _ ≤ cap * (B bits + 1)
      unfold cap
      rw [Nat.add_mul]
      have hcost : (K * 2 ^ H) * B bits ≤ (K * 2 ^ H) * (B bits + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega

theorem eccStarProgramRecords_eq_sweep (D : StrongRecursiveData) (bits : List Bool) :
    eccStarProgramRecords D bits =
      match eccLiveProgramHeader? D bits with
      | none => []
      | some (scale, clock) =>
        liveProgramRecords (natLayeredProgram (spielmanSystematicCircuit D scale) clock) := by
  cases hd : bghsv2DecodeUnary bits with
  | none => simp [eccStarProgramRecords, eccLiveProgramHeader?, eccAdapterHeader?, hd]
  | some x =>
    obtain ⟨t, u⟩ := x
    by_cases ht : eccStarLength D u.length ≤ t
    · let scale := dyadicScale u.length
      let clock := eccLiveSweepClock D scale
      have hh : eccLiveProgramHeader? D bits = some (scale, clock) :=
        (eccLiveProgramHeader?_some_iff D bits (scale, clock)).mpr ⟨t, u, hd, ht, rfl⟩
      rw [hh]
      simp only [eccStarProgramRecords, hd, ht, ite_true]
      apply congrArg liveProgramRecords
      have hclock : 0 < clock := by unfold clock eccLiveSweepClock; omega
      have hdepth := circuitDepth_le_eccLiveSweepClock D (dyadicScale_pos u.length)
      exact (natLayeredProgram_eq_of_depth_le _ hdepth hclock).symm
    · simp [eccStarProgramRecords, eccLiveProgramHeader?, eccAdapterHeader?, hd, ht]

/-- Select the native circuit renderer using the same accepted request header as the adapter. -/
noncomputable def frontierEccStarProgramRecords (D : StrongRecursiveData) (bits : List Bool) :
    List LiveProgramRecord :=
  match eccLiveProgramHeader? D bits with
  | none => []
  | some (scale, clock) =>
    let C := spielmanSystematicCircuit D scale
    let width := (Turing.MultiTapeTM.encNat C.nNodes).length
    sweptGateProgram (eccSparseNodeArgs D)
      (eccSystematicDescriptor D.n₀ (eccRecursiveNodeDescriptor D))
      (C.nNodes, (((scale, width), natOutputList C), clock))

theorem frontierEccStarProgramRecords_eq (D : StrongRecursiveData) (bits : List Bool) :
    frontierEccStarProgramRecords D bits = eccStarProgramRecords D bits := by
  rw [eccStarProgramRecords_eq_sweep]
  unfold frontierEccStarProgramRecords
  cases hh : eccLiveProgramHeader? D bits with
  | none => rfl
  | some header =>
    rcases header with ⟨scale, clock⟩
    obtain ⟨t, u, hd, ht, he⟩ := (eccLiveProgramHeader?_some_iff D bits (scale, clock)).mp hh
    cases he
    let scale := dyadicScale u.length
    let C := spielmanSystematicCircuit D scale
    let width := (Turing.MultiTapeTM.encNat C.nNodes).length
    have hdepth := circuitDepth_le_eccLiveSweepClock D (dyadicScale_pos u.length)
    have hpos : 0 < eccLiveSweepClock D scale := by unfold eccLiveSweepClock; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    change gateProgramFromData (eccSystematicDescriptor D.n₀ (eccRecursiveNodeDescriptor D))
      (C.nNodes,
      (frontierDepthAfterSweep (eccSparseNodeArgs D)
        (((scale, width), natOutputList C), eccLiveSweepClock D scale)).2.2,
        scale, natOutputList C) =
        liveProgramRecords (natLayeredProgram C (eccLiveSweepClock D scale))
    rw [hk]
    have hclock : circuitDepth C ≤ k + 1 := by
      have h : circuitDepth C ≤ eccLiveSweepClock D scale := hdepth
      rwa [hk] at h
    rw [frontierDepthAfterSweep_circuit D scale width k hclock le_rfl,
      gateProgramFromData_eq_packed, packedGateProgramFromDepth_eq]
    · exact circuitGateProgramRecords_eq C hclock (Nat.succ_pos _)
    · exact eccSystematicDescriptor_eq D scale

theorem emit_frontierEccStarProgramRecords (D : StrongRecursiveData) (bits : List Bool) :
    emitLiveProgram (frontierEccStarProgramRecords D bits) = eccStarProgramSegment D bits := by
  rw [frontierEccStarProgramRecords_eq, eccStarProgramSegment_eq_emitLiveProgram]

theorem explicitFrontierProgramRecords_eq (bits : List Bool) :
    explicitFrontierProgramRecords bits = eccStarProgramRecords explicitStrongRecursiveData bits := by
  rw [← frontierEccStarProgramRecords_eq]
  unfold explicitFrontierProgramRecords frontierEccStarProgramRecords
  cases hh : eccLiveProgramHeader? explicitStrongRecursiveData bits with
  | none => rfl
  | some p =>
    obtain ⟨t, u, hd, ht, rfl⟩ := (eccLiveProgramHeader?_some_iff _ _ _).mp hh
    unfold explicitSweptGateProgram dyadicScale
    dsimp only
    rw [strongSweptGateProgramInput_dyadic_eq]
    rfl

theorem computableInO_explicitEccStarProgramSegment :
    ∃ T S, ComputableInO (eccStarProgramSegment explicitStrongRecursiveData) encBits encBits T S := by
  obtain ⟨T, S, h⟩ := computableInO_explicitFrontierProgramRecords
  have hrecords := h.of_enc_eq (g := eccStarProgramRecords explicitStrongRecursiveData)
    fun bits => congrArg (encList liveProgramRecordEncoding) (explicitFrontierProgramRecords_eq bits).symm
  obtain ⟨_, hsegment⟩ := computableInO_eccStarProgramSegment_of_records hrecords
  exact ⟨_, _, hsegment⟩

end PCP.BGHSV05
