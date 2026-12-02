import PCP.BGHSV05.Machine.LayeredEval.SortedGather
import PCP.BGHSV05.Machine.MergeSort.Spec
import PCP.BGHSV05.Machine.Radix.Spec

/-!
# One layer of a layered circuit, as a bit-string pipeline

`PCP.BGHSV05.Machine.LayeredEval.SortedGather` proves the sorted gather correct at list level: any
slot-sorted permutation of the filled requests, paired up and applied, is the layer's output.
There the records are `ℕ × ℕ × Bool` triples, which no tape holds.

This file serializes the records as bit strings and runs the gather through a bit-string sorter,
such as the merge sort `PCP.BGHSV05.tapeSortList` (realized by
`PCP.BGHSV05.exists_tapeMergeSortTM`).  A gather record is a fixed `2 * w + 1`-bit block

```
binBE w field0 ++ binBE w field1 ++ [value]
```

read source-major (`field0 = source`) before the fetch and slot-major (`field0 = slot`) after it,
so that in both sorts the key sits in the high-order bits and
`PCP.BGHSV05.pairwise_key_tapeSortList` applies verbatim.

`layerGatherWith_eq` is the main result: with `w` wide enough to name every value position and
every slot, the pipeline

```
emit  →  sort by source  →  fetch  →  sort by slot  →  pair up and apply
```

computes exactly `layer.map (LayerGate.eval v)`, for any sorter satisfying `SortsRecords` (a
permutation that leaves the records non-decreasing in their key).  The fetch enters the proof only
as a `map`.  Section 7 shows that the width `gatherWidth l` suffices for every layer the
evaluation loop meets on a request of `l` bits, and section 8 proves the amortized time charge
of one loop iteration against `PCP.BGHSV05.layerPotential`.

## Out-of-range sources

`layeredEvalList` is total, so a gate may name a source far beyond the value vector (beyond
`2 ^ w`, in fact, so it cannot even be written into a record).  The emitter therefore clamps:
it writes `min source v.length`, whose fetched value is the same (`getD_min_length`).  The clamp
is why the composite lemma below is stated with a relabelling `s` of the source field rather than
by a direct appeal to `layer_eval_of_sorted_gather_of_perm`, whose `rs.Perm (layerRequests layer)`
would be false after clamping.

## Record width

The machine needs `w = Θ(log l)` bits per field, so `w` is not a constant: it depends on the
request.  `PCP.BGHSV05.exists_tapeMergeSortTM` is stated for each fixed `w` separately, and its
comparator `PCP.BGHSV05.compareRecordsTM` has the width in its state set (`Q := CmpPhase w`), so
it cannot serve a width read off the tape.  The layered evaluator therefore sorts with the LSD
radix sort `PCP.BGHSV05.radixSortList` of `PCP.BGHSV05.Machine.Radix.Spec`, whose machine reads its
width off a tape; section 6 states the pipeline for both sorters.
-/

namespace PCP.BGHSV05
section

/-! ### 1. Fixed-width big-endian fields -/

/-- The big-endian `w`-bit representation of `n` (truncated modulo `2 ^ w`). -/
def binBE : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => binBE w (n / 2) ++ [decide (n % 2 = 1)]

@[simp] theorem length_binBE (w n : ℕ) : (binBE w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [binBE, ih]

/-- On values it can represent, the field decodes to itself. -/
theorem recordVal_binBE (w n : ℕ) (h : n < 2 ^ w) : recordVal (binBE w n) = n := by
  induction w generalizing n with
  | zero =>
      have hn : n = 0 := by simpa using h
      subst hn; rfl
  | succ w ih =>
      have hhalf : n / 2 < 2 ^ w := by
        rw [Nat.pow_succ] at h; omega
      have hb : binBE (w + 1) n = binBE w (n / 2) ++ [decide (n % 2 = 1)] := rfl
      rw [hb, recordVal_append, ih _ hhalf]
      have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hcases with hc | hc <;> simp [hc] <;> omega

/-! ### 2. Gather records -/

/-- A gather record: two `w`-bit fields and a value bit. -/
def mkRec (w a b : ℕ) (c : Bool) : List Bool := binBE w a ++ binBE w b ++ [c]

/-- The high-order field, which is the key both sorts read. -/
def recField0 (w : ℕ) (r : List Bool) : ℕ := recordVal (r.take w)

/-- The second field. -/
def recField1 (w : ℕ) (r : List Bool) : ℕ := recordVal ((r.drop w).take w)

/-- The value bit. -/
def recVal (w : ℕ) (r : List Bool) : Bool := r.getD (2 * w) false

@[simp] theorem length_mkRec (w a b : ℕ) (c : Bool) : (mkRec w a b c).length = 2 * w + 1 := by
  simp only [mkRec, List.length_append, length_binBE, List.length_cons, List.length_nil]
  omega

@[simp] theorem recField0_mkRec {w a b : ℕ} (c : Bool) (ha : a < 2 ^ w) :
    recField0 w (mkRec w a b c) = a := by
  simp only [recField0, mkRec, List.append_assoc]
  rw [List.take_left' (by simp)]
  exact recordVal_binBE w a ha

@[simp] theorem recField1_mkRec {w a b : ℕ} (c : Bool) (hb : b < 2 ^ w) :
    recField1 w (mkRec w a b c) = b := by
  simp only [recField1, mkRec, List.append_assoc]
  rw [List.drop_left' (by simp), List.take_left' (by simp)]
  exact recordVal_binBE w b hb

@[simp] theorem recVal_mkRec (w a b : ℕ) (c : Bool) : recVal w (mkRec w a b c) = c := by
  have hlen : (mkRec w a b c).length = 2 * w + 1 := length_mkRec w a b c
  rw [recVal, List.getD_eq_getElem (hn := by omega)]
  simp only [mkRec, List.append_assoc]
  rw [List.getElem_append_right (by simp only [length_binBE]; omega)]
  simp only [length_binBE]
  rw [List.getElem_append_right (by simp only [length_binBE]; omega)]
  simp

/-! ### 3. The three passes -/

/-- **Emit.**  Two records per gate, carrying the (clamped) source in the key field and the
destination slot in the second, with an unset value bit. -/
def emitRecords (w m : ℕ) (layer : List LayerGate) : List (List Bool) :=
  (layerRequests layer).map fun r => mkRec w (min r.1 m) r.2 false

/-- **Fetch.**  Fill the value bit from the record's own source and swap the two fields, so that
the slot becomes the key of the second sort.  At list level this is a `map`; the machine
implements it as a single merge against the (index-ordered) value vector, which is legal exactly
because the records arrive source-sorted. -/
def fetchRec (w : ℕ) (v : List Bool) (r : List Bool) : List Bool :=
  mkRec w (recField1 w r) (recField0 w r) (v.getD (recField0 w r) false)

/-- **Decode.**  Read a slot-major record back as a `(source, slot, value)` triple. -/
def decodeRec (w : ℕ) (r : List Bool) : ℕ × ℕ × Bool :=
  (recField1 w r, recField0 w r, recVal w r)

@[simp] theorem length_fetchRec (w : ℕ) (v r : List Bool) :
    (fetchRec w v r).length = 2 * w + 1 := length_mkRec _ _ _ _

/-! ### 4. Slots are small, and clamping is invisible -/

/-- Every slot emitted from index `k` is below `2 * (k + #gates)`. -/
theorem slot_lt_of_mem_layerRequestsFrom (k : ℕ) (gs : List LayerGate) :
    ∀ r ∈ layerRequestsFrom k gs, r.2 < 2 * (k + gs.length) := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih =>
      intro r hr
      rcases List.mem_cons.mp hr with h | hr
      · subst h; simp only [List.length_cons]; omega
      rcases List.mem_cons.mp hr with h | hr
      · subst h; simp only [List.length_cons]; omega
      · have := ih (k + 1) r hr
        simp only [List.length_cons]
        omega

theorem slot_lt_of_mem_layerRequests (layer : List LayerGate) :
    ∀ r ∈ layerRequests layer, r.2 < 2 * layer.length := by
  intro r hr
  have := slot_lt_of_mem_layerRequestsFrom 0 layer r hr
  omega

/-- Clamping a source to the length of the value vector does not change what it fetches. -/
theorem getD_min_length (v : List Bool) (i : ℕ) :
    v.getD (min i v.length) false = v.getD i false := by
  rcases Nat.lt_or_ge i v.length with h | h
  · rw [Nat.min_eq_left (le_of_lt h)]
  · rw [Nat.min_eq_right h, List.getD_eq_default _ _ (le_refl _),
      List.getD_eq_default _ _ h]

/-! ### 5. The composite, with a relabelled source field -/

/-- `pairUp` reads only the value component, so relabelling the source field is invisible. -/
theorem pairUp_map_relabel (f : ℕ → ℕ) :
    ∀ l : List (ℕ × ℕ × Bool),
      pairUp (l.map fun t => (f t.1, t.2.1, t.2.2)) = pairUp l
  | [] => rfl
  | [_] => rfl
  | t :: u :: rest => by
      obtain ⟨a₁, a₂, a₃⟩ := t
      obtain ⟨b₁, b₂, b₃⟩ := u
      simp only [List.map_cons, pairUp]
      rw [pairUp_map_relabel f rest]

/-- A `≤`-sorted list with pairwise distinct keys is `<`-sorted. -/
theorem pairwise_lt_of_le_of_nodup {α : Type*} (key : α → ℕ) {l : List α}
    (hle : l.Pairwise fun a b => key a ≤ key b) (hnd : (l.map key).Nodup) :
    l.Pairwise fun a b => key a < key b := by
  have hne : l.Pairwise fun a b => key a ≠ key b := List.pairwise_map.mp hnd
  exact (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2

/-- **The sorted gather, with clamped sources.**  This is `layer_eval_of_sorted_gather` adapted
to an emitter that rewrites each source address through `s`; the only thing asked of `s` is that
it fetches the same value. -/
theorem applyPairs_of_perm_relabel (v : List Bool) (layer : List LayerGate) (s : ℕ → ℕ)
    (hs : ∀ i, v.getD (s i) false = v.getD i false)
    (gathered : List (ℕ × ℕ × Bool))
    (hperm : gathered.Perm
      ((layerRequests layer).map fun r => (s r.1, r.2, v.getD (s r.1) false)))
    (hsorted : gathered.Pairwise fun a b => a.2.1 < b.2.1) :
    applyPairs layer (pairUp gathered) = layer.map (LayerGate.eval v) := by
  set F := fillRequests v (layerRequests layer) with hF
  have hmap : ((layerRequests layer).map fun r => (s r.1, r.2, v.getD (s r.1) false))
      = F.map fun t => (s t.1, t.2.1, t.2.2) := by
    simp only [hF, fillRequests, List.map_map, Function.comp_def, hs]
  have hFsorted : F.Pairwise fun a b => a.2.1 < b.2.1 :=
    pairwise_slot_fillRequests (pairwise_slot_layerRequests layer)
  have hGsorted : (F.map fun t => (s t.1, t.2.1, t.2.2)).Pairwise fun a b => a.2.1 < b.2.1 :=
    List.pairwise_map.mpr hFsorted
  have heq : gathered = F.map fun t => (s t.1, t.2.1, t.2.2) :=
    eq_of_perm_of_pairwise_key_lt (fun r => r.2.1) hsorted hGsorted (hmap ▸ hperm)
  rw [heq, pairUp_map_relabel s F, hF, applyPairs_pairUp_fillRequests]

/-! ### 6. The bit-string pipeline

The pipeline is stated over an arbitrary bit-string sorter.  Only two properties of it are
used — its records permute the input's, and they come out non-decreasing in the high-order `w`-bit
key — so a machine is free to realize the sort by merge sort, by a radix sweep, or by
anything else. -/

/-- **One layer, as a bit-string pipeline**, over a sorter `sortBits` on `(2 * w + 1)`-bit
records: emit, sort by source, fetch, sort by slot, pair up and apply. -/
def layerGatherWith (sortBits : List Bool → List Bool) (w : ℕ) (v : List Bool)
    (layer : List LayerGate) : List Bool :=
  let e := (emitRecords w v.length layer).flatten
  let s₁ := sortBits e
  let f := ((chunkRecords (2 * w + 1) s₁).map (fetchRec w v)).flatten
  let s₂ := sortBits f
  applyPairs layer (pairUp ((chunkRecords (2 * w + 1) s₂).map (decodeRec w)))

/-- The two properties of a sorter the gather uses: it permutes the records, and it leaves them
non-decreasing in the high-order `w`-bit key. -/
structure SortsRecords (sortBits : List Bool → List Bool) (w : ℕ) : Prop where
  /-- Sorting permutes the record list. -/
  perm : ∀ bits, (chunkRecords (2 * w + 1) (sortBits bits)).Perm (chunkRecords (2 * w + 1) bits)
  /-- Sorting orders the records by their high-order `w`-bit key. -/
  key : ∀ bits, (chunkRecords (2 * w + 1) (sortBits bits)).Pairwise
    fun a b => recordVal (a.take w) ≤ recordVal (b.take w)

/-- The merge sort `tapeSortList` of `PCP.BGHSV05.exists_tapeMergeSortTM` satisfies
`SortsRecords`. -/
theorem sortsRecords_tapeSortList (w : ℕ) : SortsRecords (tapeSortList (2 * w + 1)) w where
  perm := by
    intro bits
    rw [chunkRecords_tapeSortList (by omega)]
    exact perm_tapeSortList _ _
  key := by
    intro bits
    rw [chunkRecords_tapeSortList (by omega)]
    exact pairwise_key_tapeSortList (by omega) w bits

/-- The LSD radix sort `radixSortList` of `PCP.BGHSV05.Machine.Radix.Spec` satisfies
`SortsRecords`.  Unlike the merge sort, its machine has no width in any state set, which is what a
machine whose record width is read off its own tape needs. -/
theorem sortsRecords_radixSortList (w : ℕ) : SortsRecords (radixSortList (2 * w + 1)) w where
  perm := fun bits => perm_radixSortList (by omega) bits
  key := fun bits => pairwise_key_radixSortList (by omega) w bits

/-- **One layer, as a bit-string pipeline**, sorting with the merge sort `tapeSortList`. -/
def layerGatherBits (w : ℕ) (v : List Bool) (layer : List LayerGate) : List Bool :=
  layerGatherWith (tapeSortList (2 * w + 1)) w v layer

/-- **One layer, as a bit-string pipeline**, sorting with the radix sort `radixSortList`. -/
def layerGatherRadix (w : ℕ) (v : List Bool) (layer : List LayerGate) : List Bool :=
  layerGatherWith (radixSortList (2 * w + 1)) w v layer

/-- The records of a flattened uniform-width record list are that list. -/
private theorem chunk_flatten_rec (w : ℕ) (rs : List (List Bool))
    (h : ∀ r ∈ rs, r.length = 2 * w + 1) :
    chunkRecords (2 * w + 1) rs.flatten = rs :=
  chunkRecords_flatten (by omega) rs h

/-- **The pipeline computes the layer.**  For any sorter satisfying `SortsRecords`, if
`v.length < 2 ^ w` and `2 * layer.length ≤ 2 ^ w`, then `layerGatherWith` returns
`layer.map (LayerGate.eval v)`.  Both width conditions hold with `w = gatherWidth l` for every
layer reached from a request of length at most `l` (`layerGatherWith_of_reachable`). -/
theorem layerGatherWith_eq {sortBits : List Bool → List Bool} {w : ℕ}
    (hsort : SortsRecords sortBits w) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length ≤ 2 ^ w) :
    layerGatherWith sortBits w v layer = layer.map (LayerGate.eval v) := by
  -- the emitted records
  have hemit_width : ∀ r ∈ emitRecords w v.length layer, r.length = 2 * w + 1 := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact length_mkRec _ _ _ _
  have hchunk_e : chunkRecords (2 * w + 1) (emitRecords w v.length layer).flatten
      = emitRecords w v.length layer := chunk_flatten_rec w _ hemit_width
  -- after the first sort
  set s₁ := sortBits (emitRecords w v.length layer).flatten with hs₁
  have hperm₁ : (chunkRecords (2 * w + 1) s₁).Perm (emitRecords w v.length layer) := by
    have h := hsort.perm (emitRecords w v.length layer).flatten
    rw [hchunk_e] at h
    rw [hs₁]
    exact h
  -- after the fetch
  set f := ((chunkRecords (2 * w + 1) s₁).map (fetchRec w v)).flatten with hf
  have hfetch_width : ∀ r ∈ (chunkRecords (2 * w + 1) s₁).map (fetchRec w v),
      r.length = 2 * w + 1 := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact length_fetchRec _ _ _
  have hchunk_f : chunkRecords (2 * w + 1) f
      = (chunkRecords (2 * w + 1) s₁).map (fetchRec w v) := chunk_flatten_rec w _ hfetch_width
  -- after the second sort
  set s₂ := sortBits f with hs₂
  have hperm₂ : (chunkRecords (2 * w + 1) s₂).Perm
      ((chunkRecords (2 * w + 1) s₁).map (fetchRec w v)) := by
    have h := hsort.perm f
    rw [hchunk_f] at h
    rw [hs₂]
    exact h
  -- the target list of triples
  set target : List (ℕ × ℕ × Bool) := (layerRequests layer).map
    fun r => (min r.1 v.length, r.2, v.getD (min r.1 v.length) false) with htarget
  have hstep : ∀ r ∈ layerRequests layer,
      decodeRec w (fetchRec w v (mkRec w (min r.1 v.length) r.2 false))
        = (min r.1 v.length, r.2, v.getD (min r.1 v.length) false) := by
    intro r hr
    have hsrc : min r.1 v.length < 2 ^ w := lt_of_le_of_lt (Nat.min_le_right _ _) hv
    have hslt : r.2 < 2 ^ w := lt_of_lt_of_le (slot_lt_of_mem_layerRequests layer r hr) hslot
    simp only [fetchRec, decodeRec, recField0_mkRec _ hsrc, recField1_mkRec _ hslt]
    rw [recField0_mkRec _ hslt, recField1_mkRec _ hsrc, recVal_mkRec]
  have hemit_decode : (emitRecords w v.length layer).map
      (fun r => decodeRec w (fetchRec w v r)) = target := by
    simp only [htarget, emitRecords, List.map_map, Function.comp_def]
    exact List.map_congr_left fun r hr => hstep r hr
  -- the gathered triples permute the target
  have hperm : ((chunkRecords (2 * w + 1) s₂).map (decodeRec w)).Perm target := by
    refine List.Perm.trans (hperm₂.map (decodeRec w)) ?_
    rw [List.map_map, ← hemit_decode]
    exact hperm₁.map _
  -- the gathered triples are slot-sorted
  have hle : ((chunkRecords (2 * w + 1) s₂).map (decodeRec w)).Pairwise
      fun a b => a.2.1 ≤ b.2.1 := by
    refine List.pairwise_map.mpr ?_
    rw [hs₂]
    exact hsort.key f
  have htarget_lt : target.Pairwise fun a b => a.2.1 < b.2.1 :=
    List.pairwise_map.mpr (pairwise_slot_layerRequests layer)
  have hnodup : (((chunkRecords (2 * w + 1) s₂).map (decodeRec w)).map fun t => t.2.1).Nodup := by
    refine (hperm.map (fun t : ℕ × ℕ × Bool => t.2.1)).nodup_iff.mpr ?_
    exact List.pairwise_map.mpr (htarget_lt.imp fun h => Nat.ne_of_lt h)
  have hlt : ((chunkRecords (2 * w + 1) s₂).map (decodeRec w)).Pairwise
      fun a b => a.2.1 < b.2.1 :=
    pairwise_lt_of_le_of_nodup (fun t : ℕ × ℕ × Bool => t.2.1) hle hnodup
  exact applyPairs_of_perm_relabel v layer (fun i => min i v.length)
    (getD_min_length v) _ hperm hlt

/-- **The pipeline computes the layer**, sorting with the merge sort `tapeSortList`. -/
theorem layerGatherBits_eq (w : ℕ) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length ≤ 2 ^ w) :
    layerGatherBits w v layer = layer.map (LayerGate.eval v) :=
  layerGatherWith_eq (sortsRecords_tapeSortList w) v layer hv hslot

/-- **The pipeline computes the layer**, sorting with the radix sort `radixSortList`. -/
theorem layerGatherRadix_eq (w : ℕ) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length ≤ 2 ^ w) :
    layerGatherRadix w v layer = layer.map (LayerGate.eval v) :=
  layerGatherWith_eq (sortsRecords_radixSortList w) v layer hv hslot

/-! ### 7. One width serves the whole run

The evaluator fixes its field width once, before it knows how wide the layers it will meet are.
`gatherWidth l = Nat.log 2 (l + 1) + 2` suffices: every value vector and every layer the run holds
is bounded by the request length, because `PCP.BGHSV05.layerPotential_le_length` bounds
`2 · size + |x| + depth` by the length of the encoded request. -/

/-- The field width the evaluator uses on a request of `l` bits, `Nat.log 2 (l + 1) + 2`; it
satisfies `l < 2 ^ gatherWidth l` and `2 * l ≤ 2 ^ gatherWidth l`. -/
def gatherWidth (l : ℕ) : ℕ := Nat.log 2 (l + 1) + 2

theorem lt_two_pow_gatherWidth (l : ℕ) : l < 2 ^ gatherWidth l := by
  have h : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (l + 1)
  have hstep : (2 : ℕ) ^ gatherWidth l = 2 * 2 ^ (Nat.log 2 (l + 1) + 1) := by
    rw [gatherWidth, show Nat.log 2 (l + 1) + 2 = (Nat.log 2 (l + 1) + 1) + 1 from rfl,
      Nat.pow_succ]
    ring
  omega

theorem two_mul_le_two_pow_gatherWidth (l : ℕ) : 2 * l ≤ 2 ^ gatherWidth l := by
  have h : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (l + 1)
  have hstep : (2 : ℕ) ^ gatherWidth l = 2 * 2 ^ (Nat.log 2 (l + 1) + 1) := by
    rw [gatherWidth, show Nat.log 2 (l + 1) + 2 = (Nat.log 2 (l + 1) + 1) + 1 from rfl,
      Nat.pow_succ]
    ring
  omega

/-- The loop consumes the program from the front. -/
theorem layerStep_iterate_fst (k : ℕ) (P : LayeredProgram) (v : List Bool) :
    (layerStep^[k] (P, v)).1 = P.drop k := by
  induction k generalizing P v with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases P with
      | nil => simpa using ih [] v
      | cons layer rest => simpa using ih rest (layer.map (LayerGate.eval v))

/-- No layer is wider than the whole program. -/
theorem length_le_size_of_mem {layer : List LayerGate} :
    ∀ {P : LayeredProgram}, layer ∈ P → layer.length ≤ P.size := by
  intro P
  induction P with
  | nil => simp
  | cons l rest ih =>
      intro h
      have hrest : LayeredProgram.size rest ≤ LayeredProgram.size (l :: rest) := by
        simp only [LayeredProgram.size, List.map_cons, List.sum_cons]
        omega
      rcases List.mem_cons.mp h with rfl | h
      · simp only [LayeredProgram.size, List.map_cons, List.sum_cons]
        omega
      · exact le_trans (ih h) hrest

/-- **Every value vector the loop holds is bounded by the input word or by the program size.** -/
theorem layerStep_iterate_snd_length_le (k : ℕ) (P : LayeredProgram) (v : List Bool) :
    (layerStep^[k] (P, v)).2.length ≤ max v.length P.size := by
  induction k generalizing P v with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases P with
      | nil =>
          have := ih [] v
          simp only [layerStep_nil, LayeredProgram.size, List.map_nil, List.sum_nil] at this ⊢
          omega
      | cons layer rest =>
          have := ih rest (layer.map (LayerGate.eval v))
          have hlayer : layer.length ≤ LayeredProgram.size (layer :: rest) := by
            simp only [LayeredProgram.size, List.map_cons, List.sum_cons]
            omega
          have hrest : LayeredProgram.size rest ≤ LayeredProgram.size (layer :: rest) := by
            simp only [LayeredProgram.size, List.map_cons, List.sum_cons]
            omega
          simp only [layerStep_cons, List.length_map] at this ⊢
          omega

/-- **One width serves the whole run.**  If the encoded request has at most `l` bits, then for every
state `(layer :: rest, v)` the loop `layerStep` reaches from `(P, x)`, the pipeline at width
`gatherWidth l` computes `layer.map (LayerGate.eval v)`.  So the machine may fix its record width
from the request length alone. -/
theorem layerGatherWith_of_reachable {sortBits : List Bool → List Bool} {l : ℕ}
    (hsort : SortsRecords sortBits (gatherWidth l))
    (P : LayeredProgram) (x : List Bool) (hl : (encodeRequest P x).length ≤ l)
    (k : ℕ) (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool)
    (hk : layerStep^[k] (P, x) = (layer :: rest, v)) :
    layerGatherWith sortBits (gatherWidth l) v layer = layer.map (LayerGate.eval v) := by
  have hpot := le_trans (layerPotential_le_length P x) hl
  have hsize : P.size ≤ l := by
    simp only [layerPotential] at hpot
    omega
  have hx : x.length ≤ l := by
    simp only [layerPotential] at hpot
    omega
  have hv : v.length ≤ l := by
    have h := layerStep_iterate_snd_length_le k P x
    rw [hk] at h
    simp only at h
    omega
  have hmem : layer ∈ P := by
    have h := layerStep_iterate_fst k P x
    rw [hk] at h
    have hd : layer ∈ P.drop k := by
      simp only at h
      rw [← h]
      simp
    exact List.mem_of_mem_drop hd
  have hlayer : 2 * layer.length ≤ 2 ^ gatherWidth l := by
    have := length_le_size_of_mem hmem
    have h2 := two_mul_le_two_pow_gatherWidth l
    omega
  exact layerGatherWith_eq hsort v layer
    (lt_of_le_of_lt hv (lt_two_pow_gatherWidth l)) hlayer

/-! ### 8. The amortized charge

`PCP.BGHSV05.loopTM_hoareTime_potential` asks each iteration to pay its running time out of a drop
in potential.  With the potential `c * layerPotential * B`, where `B` is the per-bit factor the
layer's pipeline costs (`(Nat.log 2 (l + 1) + 1) ^ 2` for the merge sort), a per-iteration cost of
`c * (|layer| + |v| + 1) * B` is exactly affordable, and the whole loop costs at most
`c * l * B`. -/

/-- **A per-iteration charge of `c · (|layer| + |v| + 1) · B` telescopes** against the potential
`c · layerPotential · B`; this is the hypothesis `loopTM_hoareTime_potential` requires. -/
theorem layerCharge_telescopes (c B t : ℕ) (layer : List LayerGate) (rest : LayeredProgram)
    (v : List Bool) (ht : t ≤ c * (layer.length + v.length + 1) * B) :
    t + c * layerPotential (layerStep (layer :: rest, v)) * B
      ≤ c * layerPotential (layer :: rest, v) * B := by
  have hstep := layerPotential_step layer rest v
  calc t + c * layerPotential (layerStep (layer :: rest, v)) * B
      ≤ c * (layer.length + v.length + 1) * B
        + c * layerPotential (layerStep (layer :: rest, v)) * B := Nat.add_le_add_right ht _
    _ = c * (layerPotential (layerStep (layer :: rest, v))
        + (layer.length + v.length + 1)) * B := by ring
    _ = c * layerPotential (layer :: rest, v) * B := by rw [hstep]

/-- The initial potential `c · layerPotential (P, x) · B` is at most `c · l · B`, where `l` is the
length of the encoded request; so the whole loop costs at most `c · l · B`. -/
theorem layerCharge_initial (c B : ℕ) (P : LayeredProgram) (x : List Bool) :
    c * layerPotential (P, x) * B ≤ c * (encodeRequest P x).length * B :=
  Nat.mul_le_mul_right B (Nat.mul_le_mul_left c (layerPotential_le_length P x))

/-- `c · l · (log₂(l + 1) + 1)² ≤ c · (l + 1) · (log₂(l + 1) + 1)²`, the form in which the loop's
time bound enters the final `ComputesInTime` statement. -/
theorem layerCharge_le_budget (c l : ℕ) :
    c * l * (Nat.log 2 (l + 1) + 1) ^ 2 ≤ c * (l + 1) * (Nat.log 2 (l + 1) + 1) ^ 2 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (by omega))

end
end PCP.BGHSV05
