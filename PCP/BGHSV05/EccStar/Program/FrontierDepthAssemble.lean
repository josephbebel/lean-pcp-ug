import PCP.BGHSV05.EccStar.Program.FrontierDepthReduce

/-! Finish a depth round from the fetched arguments and one zero seed per live gate. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev DepthAssembleInput := ℕ × List ℕ × List DepthReduceRecord
abbrev depthAssembleEncoding := encPair encNat (encPair (encList encNat) (encList depthRouteResultEncoding))

def depthSeed (a : ℕ) : DepthReduceRecord := (a, 0)
def depthSuccessor (e : DepthReduceRecord) : DepthReduceRecord := (e.1, e.2 + 1)

def depthAssembleSortInput (x : DepthAssembleInput) : ℕ × List DepthReduceRecord :=
  (x.1, x.2.1.map depthSeed ++ x.2.2.map depthSuccessor)

def depthAssembleReduceInput (x : DepthAssembleInput) : DepthReduceInput :=
  (none, (depthReturnSorted (depthAssembleSortInput x)).map some ++ [none])

def depthAssemble (x : DepthAssembleInput) : List DepthReduceRecord :=
  depthReduce (depthAssembleReduceInput x).1 (depthAssembleReduceInput x).2

theorem computableInO_depthSeed :
    ComputableInO depthSeed encNat depthRouteResultEncoding
      (fun a => (encNat a).length) (fun a => (encNat a).length) := by
  have h := (ComputableInO.id' (encMid := encNat)).prod (ComputableInO.const (encMid := encNat) 0)
  exact h.mono 2 (fun _ => by omega) (fun _ => by omega)

theorem computableInO_depthSuccessor :
    ComputableInO depthSuccessor depthRouteResultEncoding depthRouteResultEncoding
      (fun a => (depthRouteResultEncoding a).length) (fun a => (depthRouteResultEncoding a).length) := by
  have ha := ComputableInO.fst encNat encNat
  have hd := ComputableInO.snd encNat encNat
  have hinc := ComputableInDegree.natAdd.inO_one.comp_linear
    (hd.prod (ComputableInO.const (encMid := encNat) 1))
  have h := ha.prod hinc
  exact h.mono 3 (fun _ => by simp only [depthRouteResultEncoding]; omega)
    (fun _ => by simp only [depthRouteResultEncoding]; omega)

theorem computableInO_depthAssembleSortInput :
    ComputableInO depthAssembleSortInput depthAssembleEncoding depthReturnSortEncoding
      (fun x => (depthAssembleEncoding x).length) (fun x => (depthAssembleEncoding x).length) := by
  let E := encPair (encList encNat) (encList depthRouteResultEncoding)
  have hw := ComputableInO.fst encNat E
  have hi := ComputableInO.snd encNat E
  have hs := (computableInO_mapRecords_linear computableInO_depthSeed).comp_linear hi.fst'
  have hr := (computableInO_mapRecords_linear computableInO_depthSuccessor).comp_linear hi.snd'
  have h := hw.prod (hs.listAppend' hr)
  exact h.mono 3 (fun _ => by simp only [E, depthAssembleEncoding]; omega)
    (fun _ => by simp only [E, depthAssembleEncoding]; omega)

def depthReduceWireInput (rs : List DepthReduceRecord) : DepthReduceInput := (none, rs.map some ++ [none])

theorem computableInO_depthReduceWireInput :
    ComputableInO depthReduceWireInput (encList depthRouteResultEncoding) depthReduceInputEncoding
      (fun rs => (encList depthRouteResultEncoding rs).length)
      (fun rs => (encList depthRouteResultEncoding rs).length) := by
  have hmap := computableInO_mapRecords_linear (ComputableInO.some' (enc := depthRouteResultEncoding))
  have h := (ComputableInO.const (encMid := depthReduceStateEncoding) none).prod
    (hmap.listAppend' (ComputableInO.const (encMid := encList depthReduceStateEncoding) [none]))
  exact h.mono 3 (fun _ => by omega) (fun _ => by omega)

def depthAssembleBudget (d e : ℕ) (x : DepthAssembleInput) : ℕ :=
  let p := depthAssembleSortInput x
  let q := depthAssembleReduceInput x
  (depthAssembleEncoding x).length + ((depthReturnSortEncoding p).length +
    frontierRadixSortBudget depthRouteResultEncoding d (depthReturnRadixInput p)) +
    (encList depthRouteResultEncoding (depthReturnSorted p)).length +
    (depthReduceInputEncoding q).length + (q.2.length + 1) * (depthReduceWidth q + 1) ^ e + 1

theorem computableInO_depthAssemble :
    ∃ d e : ℕ, ComputableInO depthAssemble depthAssembleEncoding (encList depthRouteResultEncoding)
      (depthAssembleBudget d e) (depthAssembleBudget d e) := by
  obtain ⟨d, hs⟩ := computableInO_depthReturnSorted
  obtain ⟨c, e, hr⟩ := computableInTimeAndSpace_depthReduce
  let B (q : DepthReduceInput) := (depthReduceInputEncoding q).length +
    (q.2.length + 1) * (depthReduceWidth q + 1) ^ e + 1
  have hreduce : ComputableInO (fun q : DepthReduceInput => depthReduce q.1 q.2)
      depthReduceInputEncoding (encList depthRouteResultEncoding) B B := by
    apply ComputableInO.of_bounds hr c
    · exact fun q => Nat.mul_le_mul_left _ (Nat.le_succ (B q))
    · intro q
      apply Nat.mul_le_mul_left
      have h := Nat.le_mul_of_pos_left ((depthReduceWidth q + 1) ^ e) (Nat.succ_pos q.2.length)
      rw [Nat.succ_eq_add_one] at h
      unfold B
      omega
    · exact fun q => (hr.length_le q).trans (Nat.mul_le_mul_left _ (Nat.le_succ (B q)))
  have h := hreduce.comp' (computableInO_depthReduceWireInput.comp' (hs.comp' computableInO_depthAssembleSortInput))
  refine ⟨d, e, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [depthAssembleBudget, B, depthAssembleReduceInput, depthReduceWireInput, Nat.one_mul]
    omega

abbrev DepthRoundInput := ℕ × List ℕ × List DepthRouteEntry
abbrev depthRoundEncoding := encPair encNat (encPair (encList encNat) (encList depthRouteEntryEncoding))

def depthRoundFetchInput (x : DepthRoundInput) : ℕ × List DepthRouteEntry := (x.1, x.2.2)

def depthRoundAssembleInput (x : DepthRoundInput) : DepthAssembleInput :=
  (x.1, x.2.1, (depthRouteReturnedInput (depthRoundFetchInput x)).2)

def frontierDepthRound (x : DepthRoundInput) : List DepthReduceRecord :=
  depthAssemble (depthRoundAssembleInput x)

def frontierDepthRoundBudget (a b d e : ℕ) (x : DepthRoundInput) : ℕ :=
  4 * (depthRoundEncoding x).length + depthRouteFetchBudget a b (depthRoundFetchInput x) +
    depthAssembleBudget d e (depthRoundAssembleInput x)

/-- The sparse depth round sorts once by source and once by destination. The
zero seed list is retained across the source-address lookup. -/
theorem computableInO_frontierDepthRound :
    ∃ a b d e : ℕ, ComputableInO frontierDepthRound depthRoundEncoding (encList depthRouteResultEncoding)
      (frontierDepthRoundBudget a b d e) (frontierDepthRoundBudget a b d e) := by
  obtain ⟨a, b, hf⟩ := computableInO_depthRouteReturnedInput
  obtain ⟨d, e, ha⟩ := computableInO_depthAssemble
  let E := encPair (encList encNat) (encList depthRouteEntryEncoding)
  have hw := ComputableInO.fst encNat E
  have hs := ComputableInO.snd encNat E
  have hf' := (ComputableInO.snd encNat (encList depthRouteResultEncoding)).comp_linear
    (hf.comp' (hw.prod hs.snd'))
  have h := ha.comp' (hw.prod (hs.fst'.prod hf'))
  refine ⟨a, b, d, e, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [E, frontierDepthRoundBudget, depthRoundEncoding, depthRoundFetchInput,
      depthRoundAssembleInput, Function.comp_apply, Nat.one_mul]
    omega

end PCP.BGHSV05
