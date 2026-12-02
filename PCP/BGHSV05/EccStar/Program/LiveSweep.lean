import PCP.BGHSV05.Machine.Transducer.LiveLayering

/-! Address-level semantics for sparse circuit liveness and layer emission. -/

namespace PCP.BGHSV05.EccStarProgramMachine

open Codes.Spielman Codes.Spielman.VariableLength

noncomputable section

variable {inputs outputs : ℕ}

/-! ### 1. Sorting a `Finset (Fin n)` is sorting its addresses

`Finset.sort (· ≤ ·)` is the order `LiveLayering` §7's `sweepList` is stated in.  Mapping
`Fin.val` over it is again a sorted duplicate-free list, so it *is* the sort of the image —
which is the list a radix sorter on numerals produces. -/

/-- **The sorted live list is the sorted list of addresses.** -/
theorem map_val_sort {n : ℕ} (s : Finset (Fin n)) :
    (s.sort (· ≤ ·)).map Fin.val = (s.map Fin.valEmbedding).sort (· ≤ ·) :=
  Finset.map_sort Fin.valEmbedding s (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)

/-- The image of a list's `toFinset` under `Fin.val` is the `toFinset` of its image. -/
theorem map_valEmbedding_toFinset {n : ℕ} (l : List (Fin n)) :
    l.toFinset.map Fin.valEmbedding = (l.map Fin.val).toFinset := by
  ext v
  simp [Fin.valEmbedding, eq_comm]

/-! ### 2. The liveness sweep, over `ℕ`

§8 of `PCP.BGHSV05.Machine.Transducer.LiveLayering` delivers one sweep round as a list operation
on `List (Fin C.nNodes)`. Here it is the same round on `List ℕ`, with the out-of-range convention
`natNodeArgs C v = []`, and `map_val_sweepRound` says the two agree on everything reachable. -/

/-- The arguments of the node at a numeral address; the empty list out of range. -/
def natNodeArgs (C : SharedBinaryEncoderCircuit inputs outputs) (v : ℕ) : List ℕ :=
  if h : v < C.nNodes then (nodeArgList C ⟨v, h⟩).map Fin.val else []

@[simp] theorem natNodeArgs_val (C : SharedBinaryEncoderCircuit inputs outputs)
    (v : Fin C.nNodes) : natNodeArgs C (v : ℕ) = (nodeArgList C v).map Fin.val := by
  simp [natNodeArgs, v.isLt]

/-- **A round's scatter is at most two records per marked address**, out-of-range ones
included. -/
theorem length_natNodeArgs_le (C : SharedBinaryEncoderCircuit inputs outputs) (v : ℕ) :
    (natNodeArgs C v).length ≤ 2 := by
  rw [natNodeArgs]
  split
  · simpa using length_nodeArgList_le C _
  · simp

/-- One sweep round on addresses: scatter every marked node's arguments, then sort and dedup.
The sorter `radixSortTM_hoareTime` keeps duplicates, so the dedup is a separate pass
(`PCP.BGHSV05.EccStar.Program.Dedup`). -/
def natSweepRound (C : SharedBinaryEncoderCircuit inputs outputs) (l : List ℕ) : List ℕ :=
  ((l ++ l.flatMap (natNodeArgs C)).toFinset).sort (· ≤ ·)

theorem map_val_flatMap_nodeArgList (C : SharedBinaryEncoderCircuit inputs outputs)
    (l : List (Fin C.nNodes)) :
    (l.flatMap (nodeArgList C)).map Fin.val = (l.map Fin.val).flatMap (natNodeArgs C) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- **A round on addresses is the round on nodes.** -/
theorem map_val_sweepRound (C : SharedBinaryEncoderCircuit inputs outputs)
    (l : List (Fin C.nNodes)) :
    (sweepRound C l).map Fin.val = natSweepRound C (l.map Fin.val) := by
  rw [sweepRound, map_val_sort, map_valEmbedding_toFinset, natSweepRound,
    List.map_append, map_val_flatMap_nodeArgList]

/-- The sweep's starting list, as addresses. -/
def natOutputList (C : SharedBinaryEncoderCircuit inputs outputs) : List ℕ :=
  (List.ofFn C.outputs).map Fin.val

/-- The live-node enumeration the generator carries: `d` rounds of the address sweep. -/
def natSweepList (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) : List ℕ :=
  (natSweepRound C)^[d] (natOutputList C)

theorem map_val_iterate_sweepRound (C : SharedBinaryEncoderCircuit inputs outputs)
    (l : List (Fin C.nNodes)) (k : ℕ) :
    ((sweepRound C)^[k] l).map Fin.val = (natSweepRound C)^[k] (l.map Fin.val) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_val_sweepRound]

/-- **The address sweep computes the live list.**  The round budget must be at least one: the
starting list is the output wires in wire order, which the first round sorts and dedups. -/
theorem map_val_sweepList (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    (sweepList C (k + 1)).map Fin.val = natSweepList C (k + 1) := by
  rw [← iterate_sweepRound_eq_sweepList C (toFinset_ofFn_outputs C) k, natSweepList,
    natOutputList, map_val_iterate_sweepRound]

/-! ### 3. Addresses

`sweepGate` names its arguments by `livePos`, the node's index in the live list.  On addresses that
is the index in the address sweep, which the generator reads off as it walks it. -/

theorem idxOf_map_val {n : ℕ} (l : List (Fin n)) (a : Fin n) :
    (l.map Fin.val).idxOf (a : ℕ) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      by_cases h : b = a
      · subst h; simp
      · have h' : (b : ℕ) ≠ (a : ℕ) := fun hv => h (Fin.ext hv)
        simp [h, h', ih]

/-- The address of a node in the sweep list. -/
def natLivePos (C : SharedBinaryEncoderCircuit inputs outputs) (d v : ℕ) : ℕ :=
  (natSweepList C d).idxOf v

/-- **`livePos` is the address sweep's index.** -/
theorem natLivePos_eq (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ}
    (hk : circuitDepth C ≤ k + 1) (g : Fin C.nNodes) :
    natLivePos C (k + 1) (g : ℕ) = livePos C g := by
  rw [natLivePos, ← map_val_sweepList, idxOf_map_val, ← livePos_eq_idxOf_sweepList C hk]

/-! ### 4. The depth gather, over `ℕ`

§9 of `PCP.BGHSV05.Machine.Transducer.LiveLayering` makes the depth gather one local vector map
iterated. On addresses the same round reads each node's `≤ 2` argument slots and takes a running
`max`, so a round is one left-to-right pass over the depth vector. -/

/-- Lift a node-indexed vector to addresses; out of range it reads `0`. -/
def natLift (C : SharedBinaryEncoderCircuit inputs outputs) (f : Fin C.nNodes → ℕ) : ℕ → ℕ :=
  fun v => if h : v < C.nNodes then f ⟨v, h⟩ else 0

@[simp] theorem natLift_val (C : SharedBinaryEncoderCircuit inputs outputs)
    (f : Fin C.nNodes → ℕ) (v : Fin C.nNodes) : natLift C f (v : ℕ) = f v := by
  simp [natLift, v.isLt]

/-- One relaxation round on addresses: `0` at a leaf, one more than the largest argument depth
otherwise. -/
def natDepthStep (C : SharedBinaryEncoderCircuit inputs outputs) (dv : ℕ → ℕ) (v : ℕ) : ℕ :=
  if natNodeArgs C v = [] then 0 else ((natNodeArgs C v).map dv).foldr max 0 + 1

/-- **The address round is the node round.** -/
theorem natDepthStep_natLift (C : SharedBinaryEncoderCircuit inputs outputs)
    (dv : Fin C.nNodes → ℕ) :
    natDepthStep C (natLift C dv) = natLift C (depthStep C dv) := by
  funext v
  by_cases hv : v < C.nNodes
  · have hargs : natNodeArgs C v = (nodeArgList C ⟨v, hv⟩).map Fin.val := by
      simp [natNodeArgs, hv]
    have hlift : natLift C (depthStep C dv) v = depthStep C dv ⟨v, hv⟩ := by
      simp [natLift, hv]
    rw [natDepthStep, hargs, hlift]
    cases hn : C.node ⟨v, hv⟩ with
    | var i => simp [nodeArgList, hn, depthStep]
    | const b => simp [nodeArgList, hn, depthStep]
    | wire w => simp [nodeArgList, hn, depthStep]
    | not w => simp [nodeArgList, hn, depthStep]
    | and l r => simp [nodeArgList, hn, depthStep]
    | xor l r => simp [nodeArgList, hn, depthStep]
  · simp [natDepthStep, natNodeArgs, natLift, hv]

/-- `k` rounds of the address relaxation. -/
def natDepthRelax (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) : ℕ → ℕ :=
  (natDepthStep C)^[k] (fun _ => 0)

/-- **The address relaxation is `depthRelax`.** -/
theorem natDepthRelax_eq (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    natDepthRelax C k = natLift C (depthRelax C k) := by
  simp only [natDepthRelax, depthRelax_eq_iterate]
  induction k with
  | zero => funext v; simp [natLift]
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, natDepthStep_natLift]

/-! ### 5. The exact layer count, as one `max` over the output vector -/

/-- A `Finset.sup` over `Fin n` is a `foldr max` over the corresponding list. -/
theorem foldr_max_ofFn {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).foldr max 0 = Finset.univ.sup f := by
  rw [Finset.sup_def]
  simp [Multiset.sup_coe, List.ofFn_eq_map, List.foldr_map]

/-- The layer count the generator computes: the largest relaxed depth over the output list. -/
def natSweepDepth (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) : ℕ :=
  ((natOutputList C).map (natDepthRelax C d)).foldr max 0

/-- **The layer count is exact.**  `sweepDepth_eq_circuitDepth` then makes it `circuitDepth C`
itself, which is what fixes the length of the word (a majorant would emit extra layers). -/
theorem natSweepDepth_eq (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    natSweepDepth C d = sweepDepth C d := by
  rw [natSweepDepth, natOutputList, natDepthRelax_eq, List.map_map, sweepDepth,
    ← foldr_max_ofFn]
  simp [List.ofFn_eq_map, List.map_map, Function.comp_def]

/-! ### 6. The layer gate, over `ℕ` -/

/-- `sweepGate` with the depth test and every argument address read off the two address sweeps. -/
def natSweepGate (C : SharedBinaryEncoderCircuit inputs outputs) (d k v : ℕ) : LayerGate :=
  if natDepthRelax C d v < k then LayerGate.copy (natLivePos C d v)
  else if h : v < C.nNodes then
    match C.node ⟨v, h⟩ with
    | SharedNode.var i => LayerGate.copy i
    | SharedNode.const b => LayerGate.const b
    | SharedNode.wire w => LayerGate.copy (natLivePos C d (w : ℕ))
    | SharedNode.not w => LayerGate.neg (natLivePos C d (w : ℕ))
    | SharedNode.and l r => LayerGate.conj (natLivePos C d (l : ℕ)) (natLivePos C d (r : ℕ))
    | SharedNode.xor l r => LayerGate.excl (natLivePos C d (l : ℕ)) (natLivePos C d (r : ℕ))
  else LayerGate.const false

/-- **The address gate is `sweepGate`.** -/
theorem natSweepGate_eq (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ}
    (hk : circuitDepth C ≤ k + 1) (j : ℕ) (g : Fin C.nNodes) :
    natSweepGate C (k + 1) j (g : ℕ) = sweepGate C (k + 1) j g := by
  have hpos : ∀ w : Fin C.nNodes, natLivePos C (k + 1) (w : ℕ) = livePos C w :=
    natLivePos_eq C hk
  have hdep : natDepthRelax C (k + 1) (g : ℕ) = depthRelax C (k + 1) g := by
    rw [natDepthRelax_eq, natLift_val]
  rw [natSweepGate, sweepGate, hdep]
  by_cases hlt : depthRelax C (k + 1) g < j
  · simp only [hlt, ite_true, hpos]
  · have hg : (⟨(g : ℕ), g.isLt⟩ : Fin C.nNodes) = g := rfl
    simp only [hlt, ite_false, g.isLt, dite_true, hg]
    cases C.node g <;> simp [hpos]

/-! ### 7. The first link's word, with no `Fin` index in it -/

/-- The live-node layering read off the two address sweeps. -/
def natLayeredProgram (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) : LayeredProgram :=
  ((List.range (natSweepDepth C d)).map fun k =>
    (natSweepList C d).map (natSweepGate C d k)) ++
    [(natOutputList C).map (natSweepGate C d (natSweepDepth C d))]

/-- The encoded live-node layering, read off the two address sweeps. -/
def natProgramWord (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) : List Bool :=
  ((natLayeredProgram C d).map encodeLayer).flatten

/-- Sufficient sweeps recover the exact layered program, including its final output order. -/
theorem circuitLiveProgram_eq_natLayeredProgram (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ}
    (hk : circuitDepth C ≤ k + 1) :
    circuitLiveProgram C = natLayeredProgram C (k + 1) := by
  have hlayer : ∀ j : ℕ, (sweepList C (k + 1)).map (sweepGate C (k + 1) j) =
      (natSweepList C (k + 1)).map (natSweepGate C (k + 1) j) := by
    intro j
    rw [← map_val_sweepList, List.map_map]
    exact List.map_congr_left fun g _ => (natSweepGate_eq C hk j g).symm
  have hout : (List.ofFn fun i : Fin outputs =>
        sweepGate C (k + 1) (sweepDepth C (k + 1)) (C.outputs i)) =
      (natOutputList C).map (natSweepGate C (k + 1) (sweepDepth C (k + 1))) := by
    simp only [natOutputList, List.map_ofFn]
    exact congrArg List.ofFn
      (funext fun i => (natSweepGate_eq C hk _ (C.outputs i)).symm)
  have hprog :
      ((List.range (sweepDepth C (k + 1))).map
            (fun j => (sweepList C (k + 1)).map (sweepGate C (k + 1) j)) ++
          [List.ofFn fun i : Fin outputs =>
            sweepGate C (k + 1) (sweepDepth C (k + 1)) (C.outputs i)]) =
        ((List.range (natSweepDepth C (k + 1))).map
            (fun j => (natSweepList C (k + 1)).map (natSweepGate C (k + 1) j)) ++
          [(natOutputList C).map (natSweepGate C (k + 1) (natSweepDepth C (k + 1)))]) := by
    rw [natSweepDepth_eq]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun j _ => hlayer j)
      (congrArg (fun x => [x]) hout)
  rw [circuitLiveProgram_eq_sweep C hk, natLayeredProgram, hprog]

theorem circuitLiveProgram_eq_natWord (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ}
    (hk : circuitDepth C ≤ k + 1) :
    ((circuitLiveProgram C).map encodeLayer).flatten = natProgramWord C (k + 1) :=
  congrArg (fun P => (P.map encodeLayer).flatten) (circuitLiveProgram_eq_natLayeredProgram C hk)

/-! ### 9. What a round costs, and what it leaves behind

Two facts about one sweep round: a round hands the sorter at most `3 ·` the
marked list, and it hands the next round a list that is ascending and duplicate-free — the shape
`radixSortTM_hoareTime` followed by the compaction pass `destutterTM` produces
(`PCP.BGHSV05.EccStar.Program.Destutter`). -/

theorem length_flatMap_natNodeArgs_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (l : List ℕ) : (l.flatMap (natNodeArgs C)).length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha := length_natNodeArgs_le C a
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- **A round's record stream is at most three times the marked list.** -/
theorem length_natSweepRound_records_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (l : List ℕ) : (l ++ l.flatMap (natNodeArgs C)).length ≤ 3 * l.length := by
  have := length_flatMap_natNodeArgs_le C l
  simp only [List.length_append]
  omega

theorem natSweepList_succ (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    natSweepList C (d + 1) = natSweepRound C (natSweepList C d) :=
  Function.iterate_succ_apply' _ _ _

/-- **A round leaves an ascending list.** -/
theorem pairwise_natSweepList (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    (natSweepList C (d + 1)).Pairwise (· ≤ ·) := by
  rw [natSweepList_succ, natSweepRound]
  exact Finset.pairwise_sort _ _

/-- **A round leaves no duplicates.** -/
theorem nodup_natSweepList (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    (natSweepList C (d + 1)).Nodup := by
  rw [natSweepList_succ, natSweepRound]
  exact Finset.sort_nodup _ _

/-- **The marked list never exceeds the live count**, which is `O(l)` for the Spielman circuit
(`exists_spielmanSystematicCircuit_liveCount_le`).  This is what keeps the pass out of `Θ(l²)`. -/
theorem length_natSweepList_le (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    (natSweepList C (k + 1)).length ≤ liveCount C := by
  rw [← map_val_sweepList, List.length_map]
  exact length_sweepList_le C (k + 1)

/-- **The layer count the address pass computes is `circuitDepth` exactly.**  Not a majorant: an
extra layer is a different word, and `ComputesInTime` grades the word. -/
theorem natSweepDepth_eq_circuitDepth (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) : natSweepDepth C d = circuitDepth C := by
  rw [natSweepDepth_eq, sweepDepth_eq_circuitDepth C hd]

theorem natLayeredProgram_eq_of_depth_le (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hpos : 0 < d) :
    natLayeredProgram C d = circuitLiveProgram C := by
  cases d with
  | zero => omega
  | succ k => exact (circuitLiveProgram_eq_natLayeredProgram C hd).symm

end

end PCP.BGHSV05.EccStarProgramMachine
