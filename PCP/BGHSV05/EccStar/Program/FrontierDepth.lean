import PCP.BGHSV05.EccStar.Program.LiveSweep

/-! Depth relaxation on the sparse list of marked circuit addresses. -/

namespace PCP.BGHSV05

open Codes.Spielman EccStarProgramMachine

theorem natSweepList_args_closed {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    {d : ℕ} (hd : circuitDepth C ≤ d) (hdpos : 0 < d) {a b : ℕ}
    (ha : a ∈ natSweepList C d) (hb : b ∈ natNodeArgs C a) : b ∈ natSweepList C d := by
  cases d with
  | zero => omega
  | succ k =>
    rw [← map_val_sweepList C k] at ha ⊢
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    rw [natNodeArgs_val] at hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    apply List.mem_map.mpr
    refine ⟨u, ?_, rfl⟩
    rw [sweepList, ← liveFinset_eq_liveSweep C hd] at hv ⊢
    simp only [Finset.mem_sort, liveFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact live_of_mem_nodeArgList C hu hv

/-- The depth attached to a live address. Addresses absent from the table read as zero. -/
def sparseDepthAt (table : List (ℕ × ℕ)) (address : ℕ) : ℕ :=
  ((table.find? fun entry => entry.1 == address).getD (0, 0)).2

theorem sparseDepthAt_map {addresses : List ℕ} (depth : ℕ → ℕ) {a : ℕ}
    (ha : a ∈ addresses) : sparseDepthAt (addresses.map fun b => (b, depth b)) a = depth a := by
  induction addresses with
  | nil => simp at ha
  | cons b rest ih =>
    by_cases hb : b = a
    · subst b
      simp [sparseDepthAt]
    · have hr : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hb)
      simpa [sparseDepthAt, hb] using ih hr

theorem sparseDepthAt_dropBelow (table : List (ℕ × ℕ)) {cut address : ℕ} (h : cut ≤ address) :
    sparseDepthAt (table.dropWhile fun entry => decide (entry.1 < cut)) address =
      sparseDepthAt table address := by
  induction table with
  | nil => rfl
  | cons entry tail ih =>
    by_cases hcut : entry.1 < cut
    · have hne : entry.1 ≠ address := by omega
      simpa [sparseDepthAt, hcut, hne] using ih
    · simp [hcut]

def sparseDepthHead (table : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  let entry := table.headD (a, 0)
  if entry.1 = a then entry.2 else 0

theorem sparseDepthHead_dropBelow (table : List (ℕ × ℕ)) (a : ℕ)
    (hs : table.Pairwise fun p q => p.1 ≤ q.1) :
    sparseDepthHead (table.dropWhile fun entry => decide (entry.1 < a)) a = sparseDepthAt table a := by
  induction table with
  | nil => simp [sparseDepthHead, sparseDepthAt]
  | cons entry tail ih =>
    have ⟨hfirst, htail⟩ := List.pairwise_cons.mp hs
    by_cases hlt : entry.1 < a
    · have hne : entry.1 ≠ a := by omega
      simpa [List.dropWhile_cons, hlt, sparseDepthAt, hne] using ih htail
    · by_cases heq : entry.1 = a
      · simp [sparseDepthAt, sparseDepthHead, heq]
      · have hnone : tail.find? (fun q => q.1 == a) = none := by
          apply List.find?_eq_none.mpr
          intro q hq
          have hle := hfirst q hq
          have hne : q.1 ≠ a := by omega
          simpa using hne
        simp [hlt, sparseDepthAt, sparseDepthHead, heq, hnone]

/-- Gather depths for ordered requests by advancing the table cursor past earlier addresses.
Only the first remaining entry is examined, even when the requested key is absent. -/
def sparseDepthGather : List (ℕ × ℕ) → List ℕ → List ℕ
  | _, [] => []
  | table, a :: requests =>
    let remaining := table.dropWhile fun entry => decide (entry.1 < a)
    sparseDepthHead remaining a :: sparseDepthGather remaining requests

theorem sparseDepthGather_eq_map (table : List (ℕ × ℕ)) (requests : List ℕ)
    (ht : table.Pairwise fun p q => p.1 ≤ q.1)
    (hs : requests.Pairwise (· ≤ ·)) : sparseDepthGather table requests = requests.map (sparseDepthAt table) := by
  induction requests generalizing table with
  | nil => rfl
  | cons a requests ih =>
    have ⟨hmin, htail⟩ := List.pairwise_cons.mp hs
    rw [sparseDepthGather]
    dsimp only
    rw [List.map_cons, sparseDepthHead_dropBelow table a ht,
      ih _ (ht.sublist (List.dropWhile_sublist _)) htail]
    congr 1
    apply List.map_congr_left
    intro b hb
    exact sparseDepthAt_dropBelow table (hmin b hb)

/-- Each table entry is skipped at most once, and each request examines one head. -/
def sparseDepthGatherChecks : List (ℕ × ℕ) → List ℕ → ℕ
  | _, [] => 0
  | table, a :: requests =>
    let remaining := table.dropWhile fun entry => decide (entry.1 < a)
    table.length - remaining.length + 1 + sparseDepthGatherChecks remaining requests

theorem sparseDepthGatherChecks_le (table : List (ℕ × ℕ)) (requests : List ℕ) :
    sparseDepthGatherChecks table requests ≤ table.length + requests.length := by
  induction requests generalizing table with
  | nil => exact Nat.zero_le _
  | cons a requests ih =>
    let remaining := table.dropWhile fun entry => decide (entry.1 < a)
    have h := ih remaining
    have hsub : remaining.length ≤ table.length := (List.dropWhile_sublist _).length_le
    change table.length - remaining.length + 1 + sparseDepthGatherChecks remaining requests ≤
      table.length + (requests.length + 1)
    omega

/-- One depth round visits only marked addresses and reads their argument depths
from the previous round. -/
def sparseDepthRound (args : ℕ → List ℕ) (addresses : List ℕ) (table : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  addresses.map fun a =>
    (a, if args a = [] then 0 else ((args a).map (sparseDepthAt table)).foldr max 0 + 1)

theorem sparseDepthRound_eq {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (addresses : List ℕ) (depth : ℕ → ℕ)
    (hclosed : ∀ a ∈ addresses, ∀ b ∈ natNodeArgs C a, b ∈ addresses) :
    sparseDepthRound (natNodeArgs C) addresses (addresses.map fun a => (a, depth a)) =
      addresses.map (fun a => (a, natDepthStep C depth a)) := by
  unfold sparseDepthRound
  apply List.map_congr_left
  intro a ha
  unfold natDepthStep
  have h : (natNodeArgs C a).map (sparseDepthAt (addresses.map fun b => (b, depth b))) =
      (natNodeArgs C a).map depth := by
    apply List.map_congr_left
    intro b hb
    exact sparseDepthAt_map depth (hclosed a ha b hb)
  rw [h]

theorem sparseDepthRelax_eq {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    {clock : ℕ} (hclock : circuitDepth C ≤ clock) (hpos : 0 < clock) (rounds : ℕ) :
    let addresses := natSweepList C clock
    (sparseDepthRound (natNodeArgs C) addresses)^[rounds] (addresses.map fun a => (a, 0)) =
      addresses.map (fun a => (a, natDepthRelax C rounds a)) := by
  intro addresses
  induction rounds with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, sparseDepthRound_eq C _ _
      (fun a ha b hb => natSweepList_args_closed C hclock hpos ha hb)]
    congr 1
    funext a
    simp only [natDepthRelax, Function.iterate_succ_apply']

theorem sparseDepthRelax_lookup {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    {clock : ℕ} (hclock : circuitDepth C ≤ clock) (hpos : 0 < clock)
    (v : Fin C.nNodes) (hv : LiveNode C v) :
    let addresses := natSweepList C clock
    sparseDepthAt ((sparseDepthRound (natNodeArgs C) addresses)^[clock]
      (addresses.map fun a => (a, 0))) v.val = nodeDepth C v := by
  intro addresses
  have hmem : v.val ∈ addresses := by
    change v.val ∈ natSweepList C clock
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [← map_val_sweepList C k]
    apply List.mem_map.mpr
    refine ⟨v, ?_, rfl⟩
    rw [sweepList, ← liveFinset_eq_liveSweep C hclock]
    simpa [liveFinset] using hv
  rw [sparseDepthRelax_eq C hclock hpos clock, sparseDepthAt_map _ hmem,
    natDepthRelax_eq, natLift_val, depthRelax_eq_nodeDepth_of_live C hclock hv]

end PCP.BGHSV05
