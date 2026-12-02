import PCP.BGHSV05.Machine.LayeredEval.Body

/-!
# The layer body with the value vector merged into the sort

`PCP.BGHSV05.Machine.LayeredEval.Body` specifies the fetch pass as a `map`: complete each record
with `v.getD source false`.  A machine cannot run that directly.  The records arrive source-sorted,
so the value tape is swept monotonically, and deciding when the sweep has reached a record's source
means comparing a `w`-bit binary key against the cursor: a binary position counter and a `w`-bit
comparator, both at a width supplied on a tape.  The radix sort of
`PCP.BGHSV05.Machine.Radix.Control` is built so that no such counter or comparator is needed, and
this file arranges the same for the fetch.

Merging the value vector into the sort removes both.  Emit, besides the two request records per
gate, one *value record* per position `j ≤ |v|`:

| record  | key           | secondary  | code        | value          |
| ------- | ------------- | ---------- | ----------- | -------------- |
| value   | `j`           | `0`        | `valueCode` | `v.getD j false` |
| request | `min src |v|` | `slot + 1` | `gateCode`  | `false`        |

Sorting on the high-order `2 * w` bits orders by `(key, secondary)`, so every request record is
immediately preceded by the value record for its own source; the clamp `min src |v|` is why
`j = |v|` must be emitted too.  The fetch pass `fetchStream` is then a streaming fold carrying one
`Bool`: on a value record set the carry, on a request record write it out with the carry, dropping
the value records.  The fetch pass makes no comparison at all.

The correctness proof is a list-level argument.  All `(key, secondary)` pairs are distinct, so
`eq_of_perm_of_pairwise_key_lt` identifies the sorted list with the canonical grouping

```
(List.range (|v| + 1)).flatMap (fun s => value record s :: requests with source s)
```

over which the fold computes by induction on the range.  The main results are
`layerMergedWith_eq` (the merged pipeline computes the layer, for any sorter satisfying
`SortsRecordsAt`), `layerMergedRadix_eq` (the same through the radix sort) and
`layerMergedWith_of_reachable` (the width `bodyWidth l` serves every layer the evaluation loop
reaches from a request of `l` bits).
-/

namespace PCP.BGHSV05
section

/-! ### 1. Permutation lemmas -/

theorem perm_append_swap_left {α : Type*} (X A B : List α) :
    (X ++ (A ++ B)).Perm (A ++ (X ++ B)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right B List.perm_append_comm

/-- Pulling the head out of every block of a `flatMap`. -/
theorem flatMap_cons_perm {β : Type*} (a : ℕ → β) (g : ℕ → List β) :
    ∀ ns : List ℕ, (ns.flatMap fun s => a s :: g s).Perm (ns.map a ++ ns.flatMap g) := by
  intro ns
  induction ns with
  | nil => simp
  | cons n ns ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.cons_append]
      refine List.Perm.cons _ ?_
      exact (List.Perm.append_left (g n) ih).trans (perm_append_swap_left _ _ _)

/-- Inserting an element into the block it belongs to. -/
theorem flatMap_insert_perm {β : Type*} (g : ℕ → List β) (x : β) (s₀ : ℕ) :
    ∀ ns : List ℕ, s₀ ∈ ns → ns.Nodup →
      (ns.flatMap fun s => if s₀ = s then x :: g s else g s).Perm (x :: ns.flatMap g) := by
  intro ns
  induction ns with
  | nil => intro h; simp at h
  | cons n ns ih =>
      intro hmem hnd
      by_cases hn : s₀ = n
      · subst hn
        have htail : (ns.flatMap fun s => if s₀ = s then x :: g s else g s) = ns.flatMap g := by
          refine List.flatMap_congr ?_
          intro s hs
          have : s₀ ≠ s := by
            intro h; subst h
            exact (List.nodup_cons.mp hnd).1 hs
          simp [this]
        simp only [List.flatMap_cons, htail]
        simp
      · have hmem' : s₀ ∈ ns := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h hn
          · exact h
        simp only [List.flatMap_cons, ite_eq_right hn]
        exact (List.Perm.append_left (g n) (ih hmem' (List.nodup_cons.mp hnd).2)).trans
          List.perm_middle

/-- Bucketing by a key bounded by `n`: concatenating the filters `key = s` for `s < n` permutes the
list. -/
theorem flatMap_filter_perm {β : Type*} (key : β → ℕ) (n : ℕ) :
    ∀ L : List β, (∀ x ∈ L, key x < n) →
      ((List.range n).flatMap fun s => L.filter fun y => decide (key y = s)).Perm L := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x L ih =>
      intro hb
      have hx : key x < n := hb x (by simp)
      have hstep : ((List.range n).flatMap fun s =>
          (x :: L).filter fun y => decide (key y = s))
          = (List.range n).flatMap fun s =>
              if key x = s then x :: L.filter (fun y => decide (key y = s))
              else L.filter fun y => decide (key y = s) := by
        refine List.flatMap_congr ?_
        intro s _
        by_cases h : key x = s <;> simp [h]
      rw [hstep]
      refine (flatMap_insert_perm _ x (key x) (List.range n) (by simp [hx])
        (List.nodup_range)).trans ?_
      exact List.Perm.cons x (ih fun y hy => hb y (by simp [hy]))

/-! ### 2. The merged record set and its canonical order -/

/-- The tag that distinguishes a value record from a request record. -/
def valueCode : ℕ := 6

theorem gateCode_ne_valueCode (g : LayerGate) : gateCode g ≠ valueCode := by
  have h := gateCode_le g
  simp only [valueCode]
  omega

/-- The value record for position `j`: key `j`, secondary `0`, tag `valueCode`. -/
def valueRec (w : ℕ) (v : List Bool) (j : ℕ) : List Bool :=
  mkRec3 w j 0 valueCode (v.getD j false)

/-- The request record for a coded request: key the clamped source, secondary `slot + 1`. -/
def requestRec (w m : ℕ) (r : ℕ × ℕ × ℕ) : List Bool :=
  mkRec3 w (min r.1 m) (r.2.1 + 1) r.2.2 false

/-- **What the emit pass writes**: one value record per position `j ≤ |v|`, then two request
records per gate. -/
def emitMerged (w : ℕ) (v : List Bool) (layer : List LayerGate) : List (List Bool) :=
  (List.range (v.length + 1)).map (valueRec w v)
    ++ (layerCoded layer).map (requestRec w v.length)

/-- The requests whose clamped source is `s`. -/
def requestsAt (v : List Bool) (layer : List LayerGate) (s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (layerCoded layer).filter fun r => decide (min r.1 v.length = s)

/-- One block of the canonical order: the value record for `s`, then the requests that read it. -/
def canonBlock (w : ℕ) (v : List Bool) (layer : List LayerGate) (s : ℕ) : List (List Bool) :=
  valueRec w v s :: (requestsAt v layer s).map (requestRec w v.length)

/-- **The canonical sorted order**: the blocks, in increasing source order. -/
def canonMerged (w : ℕ) (v : List Bool) (layer : List LayerGate) : List (List Bool) :=
  (List.range (v.length + 1)).flatMap (canonBlock w v layer)

/-- Every request's clamped source is a position the value records cover. -/
theorem clamped_lt (v : List Bool) (layer : List LayerGate) :
    ∀ r ∈ layerCoded layer, min r.1 v.length < v.length + 1 := by
  intro r _
  have := Nat.min_le_right r.1 v.length
  omega

/-- **The canonical order is a permutation of what the emit pass writes.** -/
theorem canonMerged_perm (w : ℕ) (v : List Bool) (layer : List LayerGate) :
    (canonMerged w v layer).Perm (emitMerged w v layer) := by
  refine (flatMap_cons_perm (valueRec w v)
    (fun s => (requestsAt v layer s).map (requestRec w v.length))
    (List.range (v.length + 1))).trans ?_
  refine List.Perm.append_left _ ?_
  have hmap : ((List.range (v.length + 1)).flatMap fun s =>
      (requestsAt v layer s).map (requestRec w v.length))
      = ((List.range (v.length + 1)).flatMap (requestsAt v layer)).map
          (requestRec w v.length) := by
    rw [List.map_flatMap]
  rw [hmap]
  refine List.Perm.map _ ?_
  exact flatMap_filter_perm (fun r : ℕ × ℕ × ℕ => min r.1 v.length) (v.length + 1)
    (layerCoded layer) (clamped_lt v layer)

/-! ### 3. The sort key, and the canonical order is sorted by it -/

/-- The `2 * w`-bit sort key of a record: the source, then the secondary key. -/
def keyOf (w : ℕ) (r : List Bool) : ℕ := recordVal (r.take (2 * w))

theorem keyOf_mkRec3 {w a b cd : ℕ} (val : Bool) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    keyOf w (mkRec3 w a b cd val) = a * 2 ^ w + b := by
  have hsplit : mkRec3 w a b cd val = (binBE w a ++ binBE w b) ++ (binBE w cd ++ [val]) := by
    simp only [mkRec3, List.append_assoc]
  rw [keyOf, hsplit, List.take_left' (by simp; omega), recordVal_append, length_binBE,
    recordVal_binBE w a ha, recordVal_binBE w b hb]

theorem keyOf_valueRec (w : ℕ) (v : List Bool) {j : ℕ} (hj : j < 2 ^ w) :
    keyOf w (valueRec w v j) = j * 2 ^ w := by
  rw [valueRec, keyOf_mkRec3 _ hj (Nat.two_pow_pos w)]
  omega

theorem keyOf_requestRec {w m : ℕ} {r : ℕ × ℕ × ℕ} (hs : min r.1 m < 2 ^ w)
    (hb : r.2.1 + 1 < 2 ^ w) :
    keyOf w (requestRec w m r) = min r.1 m * 2 ^ w + (r.2.1 + 1) := by
  rw [requestRec, keyOf_mkRec3 _ hs hb]

/-- A request in block `s` is a request of the layer, and its clamped source is `s`. -/
theorem requestsAt_spec {v : List Bool} {layer : List LayerGate} {s : ℕ}
    {r : ℕ × ℕ × ℕ} (hr : r ∈ requestsAt v layer s) :
    r ∈ layerCoded layer ∧ min r.1 v.length = s := by
  have h := List.mem_filter.mp hr
  exact ⟨h.1, by simpa using h.2⟩

/-- The requests of one block are still strictly slot-ordered. -/
theorem pairwise_requestsAt (v : List Bool) (layer : List LayerGate) (s : ℕ) :
    (requestsAt v layer s).Pairwise fun a b => a.2.1 < b.2.1 :=
  (pairwise_slot_layerCoded layer).filter _

/-- Every key in block `s` lies in `[s * 2 ^ w, (s + 1) * 2 ^ w)`. -/
theorem keyOf_canonBlock_bounds {w : ℕ} {v : List Bool} {layer : List LayerGate} {s : ℕ}
    (hslot : 2 * layer.length + 1 < 2 ^ w) (hs : s < 2 ^ w) :
    ∀ r ∈ canonBlock w v layer s,
      s * 2 ^ w ≤ keyOf w r ∧ keyOf w r < (s + 1) * 2 ^ w := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [keyOf_valueRec w v hs]
    constructor
    · omega
    · have : (s + 1) * 2 ^ w = s * 2 ^ w + 2 ^ w := by ring
      have := Nat.two_pow_pos w
      omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hqc, hqs⟩ := requestsAt_spec hq
    have hb : q.2.1 + 1 < 2 ^ w := by
      have := slot_lt_of_mem_layerCoded layer q hqc
      omega
    have hsrc : min q.1 v.length < 2 ^ w := by omega
    rw [keyOf_requestRec hsrc hb, hqs]
    have hexp : (s + 1) * 2 ^ w = s * 2 ^ w + 2 ^ w := by ring
    omega

/-- **Each block is strictly key-sorted.** -/
theorem sorted_canonBlock {w : ℕ} {v : List Bool} {layer : List LayerGate} {s : ℕ}
    (hslot : 2 * layer.length + 1 < 2 ^ w) (hs : s < 2 ^ w) :
    (canonBlock w v layer s).Pairwise fun a b => keyOf w a < keyOf w b := by
  refine List.Pairwise.cons ?_ ?_
  · intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hqc, hqs⟩ := requestsAt_spec hq
    have hbnd : q.2.1 + 1 < 2 ^ w := by
      have := slot_lt_of_mem_layerCoded layer q hqc
      omega
    have hsrc : min q.1 v.length < 2 ^ w := by omega
    rw [keyOf_valueRec w v hs, keyOf_requestRec hsrc hbnd, hqs]
    omega
  · refine List.pairwise_map.mpr ?_
    refine List.Pairwise.imp_of_mem ?_ (pairwise_requestsAt v layer s)
    intro a b ha hb hab
    obtain ⟨hac, has⟩ := requestsAt_spec ha
    obtain ⟨hbc, hbs⟩ := requestsAt_spec hb
    have hba : a.2.1 + 1 < 2 ^ w := by
      have := slot_lt_of_mem_layerCoded layer a hac
      omega
    have hbb : b.2.1 + 1 < 2 ^ w := by
      have := slot_lt_of_mem_layerCoded layer b hbc
      omega
    rw [keyOf_requestRec (by omega) hba, keyOf_requestRec (by omega) hbb, has, hbs]
    omega

/-- For `n ≤ 2 ^ w`, the first `n` blocks of the canonical order are strictly key-sorted and all
their keys are below `n * 2 ^ w`. -/
theorem sorted_canonUpto {w : ℕ} {v : List Bool} {layer : List LayerGate}
    (hslot : 2 * layer.length + 1 < 2 ^ w) :
    ∀ n, n ≤ 2 ^ w →
      ((List.range n).flatMap (canonBlock w v layer)).Pairwise
          (fun a b => keyOf w a < keyOf w b) ∧
      ∀ r ∈ (List.range n).flatMap (canonBlock w v layer), keyOf w r < n * 2 ^ w := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
      intro hn
      obtain ⟨hsorted, hbound⟩ := ih (by omega)
      have hsplit : (List.range (n + 1)).flatMap (canonBlock w v layer)
          = (List.range n).flatMap (canonBlock w v layer) ++ canonBlock w v layer n := by
        rw [List.range_succ, List.flatMap_append]
        simp
      rw [hsplit]
      have hexp : (n + 1) * 2 ^ w = n * 2 ^ w + 2 ^ w := by ring
      have hpos := Nat.two_pow_pos w
      refine ⟨List.pairwise_append.mpr ⟨hsorted, sorted_canonBlock hslot (by omega), ?_⟩, ?_⟩
      · intro a ha b hb
        have h1 := hbound a ha
        have h2 := (keyOf_canonBlock_bounds hslot (by omega) b hb).1
        omega
      · intro r hr
        rcases List.mem_append.mp hr with h | h
        · have := hbound r h
          omega
        · exact (keyOf_canonBlock_bounds hslot (by omega) r h).2

theorem sorted_canonMerged {w : ℕ} {v : List Bool} {layer : List LayerGate}
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length + 1 < 2 ^ w) :
    (canonMerged w v layer).Pairwise fun a b => keyOf w a < keyOf w b :=
  (sorted_canonUpto hslot (v.length + 1) (by omega)).1

/-! ### 4. The fetch pass: a streaming fold carrying one `Bool` -/

theorem recF2_valueRec (w : ℕ) (v : List Bool) (j : ℕ) (hval : valueCode < 2 ^ w) :
    recF2 w (valueRec w v j) = valueCode := recF2_mkRec3 _ hval

theorem recVal3_valueRec (w : ℕ) (v : List Bool) (j : ℕ) :
    recVal3 w (valueRec w v j) = v.getD j false := recVal3_mkRec3 _ _ _ _ _

theorem recF2_requestRec {w m : ℕ} {r : ℕ × ℕ × ℕ} (h : r.2.2 < 2 ^ w) :
    recF2 w (requestRec w m r) = r.2.2 := recF2_mkRec3 _ h

theorem recField0_requestRec {w m : ℕ} {r : ℕ × ℕ × ℕ} (h : min r.1 m < 2 ^ w) :
    recField0 w (requestRec w m r) = min r.1 m := recField0_mkRec3 _ h

theorem recField1_requestRec {w m : ℕ} {r : ℕ × ℕ × ℕ} (h : r.2.1 + 1 < 2 ^ w) :
    recField1 w (requestRec w m r) = r.2.1 + 1 := recField1_mkRec3 _ h

/-- **The fetch pass.**  Sweep the sorted records carrying one `Bool`: a value record sets the
carry, a request record is written out with the carry and the value records are dropped.  The two
key fields are swapped on the way out, so the slot becomes the key of the second sort. -/
def fetchStream (w : ℕ) : Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | cur, r :: rest =>
      if recF2 w r = valueCode then fetchStream w (recVal3 w r) rest
      else mkRec3 w (recField1 w r) (recField0 w r) (recF2 w r) cur :: fetchStream w cur rest

/-- A run of request records is written out with the carry unchanged. -/
theorem fetchStream_requests (w m : ℕ) (cur : Bool) (rest : List (List Bool)) :
    ∀ reqs : List (ℕ × ℕ × ℕ),
      (∀ r ∈ reqs, r.2.2 ≠ valueCode) → (∀ r ∈ reqs, r.2.2 < 2 ^ w) →
      (∀ r ∈ reqs, min r.1 m < 2 ^ w) → (∀ r ∈ reqs, r.2.1 + 1 < 2 ^ w) →
      fetchStream w cur (reqs.map (requestRec w m) ++ rest)
        = reqs.map (fun r => mkRec3 w (r.2.1 + 1) (min r.1 m) r.2.2 cur)
          ++ fetchStream w cur rest := by
  intro reqs
  induction reqs with
  | nil => intro _ _ _ _; rfl
  | cons r reqs ih =>
      intro hne hcd hsrc hsl
      have hr₂ : recF2 w (requestRec w m r) = r.2.2 := recF2_requestRec (hcd r (by simp))
      simp only [List.map_cons, List.cons_append, fetchStream, hr₂,
        recField0_requestRec (hsrc r (by simp)), recField1_requestRec (hsl r (by simp))]
      rw [ih (fun q hq => hne q (by simp [hq])) (fun q hq => hcd q (by simp [hq]))
        (fun q hq => hsrc q (by simp [hq])) (fun q hq => hsl q (by simp [hq])),
        ite_eq_right (hne r (by simp))]

/-- **One block of the sweep.**  The value record sets the carry; the requests that read it are
written out with it. -/
theorem fetchStream_canonBlock {w : ℕ} {v : List Bool} {layer : List LayerGate} {s : ℕ}
    (hval : valueCode < 2 ^ w) (hslot : 2 * layer.length + 1 < 2 ^ w) (hs : s < 2 ^ w)
    (cur : Bool) (rest : List (List Bool)) :
    fetchStream w cur (canonBlock w v layer s ++ rest)
      = (requestsAt v layer s).map
          (fun r => mkRec3 w (r.2.1 + 1) (min r.1 v.length) r.2.2 (v.getD r.1 false))
        ++ fetchStream w (v.getD s false) rest := by
  have hcd : ∀ r ∈ requestsAt v layer s, r.2.2 < 2 ^ w := by
    intro r hr
    have := code_le_of_mem_layerCoded layer r (requestsAt_spec hr).1
    simp only [valueCode] at hval
    omega
  have hne : ∀ r ∈ requestsAt v layer s, r.2.2 ≠ valueCode := by
    intro r hr
    have := code_le_of_mem_layerCoded layer r (requestsAt_spec hr).1
    simp only [valueCode]
    omega
  have hsrc : ∀ r ∈ requestsAt v layer s, min r.1 v.length < 2 ^ w := by
    intro r hr
    rw [(requestsAt_spec hr).2]; exact hs
  have hsl : ∀ r ∈ requestsAt v layer s, r.2.1 + 1 < 2 ^ w := by
    intro r hr
    have := slot_lt_of_mem_layerCoded layer r (requestsAt_spec hr).1
    omega
  show fetchStream w cur (valueRec w v s :: ((requestsAt v layer s).map (requestRec w v.length)
    ++ rest)) = _
  rw [fetchStream, ite_eq_left (recF2_valueRec w v s hval), recVal3_valueRec,
    fetchStream_requests w v.length (v.getD s false) rest _ hne hcd hsrc hsl]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  rw [(requestsAt_spec hr).2] at *
  congr 1
  rw [← (requestsAt_spec hr).2, getD_min_length]

/-- **The whole sweep**, block by block. -/
theorem fetchStream_blocks {w : ℕ} {v : List Bool} {layer : List LayerGate}
    (hval : valueCode < 2 ^ w) (hslot : 2 * layer.length + 1 < 2 ^ w) :
    ∀ (ns : List ℕ), (∀ s ∈ ns, s < 2 ^ w) → ∀ cur : Bool,
      fetchStream w cur (ns.flatMap (canonBlock w v layer))
        = ns.flatMap fun s => (requestsAt v layer s).map
            (fun r => mkRec3 w (r.2.1 + 1) (min r.1 v.length) r.2.2 (v.getD r.1 false)) := by
  intro ns
  induction ns with
  | nil => intro _ _; rfl
  | cons n ns ih =>
      intro hb cur
      simp only [List.flatMap_cons]
      rw [fetchStream_canonBlock hval hslot (hb n (by simp)) cur,
        ih (fun s hs => hb s (by simp [hs]))]

/-! ### 5. The apply pass ignores the sort key -/

/-- `applyCoded` reads only the opcode and the value, so relabelling the slot is invisible. -/
theorem applyCoded_map_fst (f : ℕ → ℕ) :
    ∀ l : List (ℕ × ℕ × Bool),
      applyCoded (l.map fun t => (f t.1, t.2.1, t.2.2)) = applyCoded l
  | [] => rfl
  | [_] => rfl
  | t :: u :: rest => by
      obtain ⟨a₁, a₂, a₃⟩ := t
      obtain ⟨b₁, b₂, b₃⟩ := u
      simp only [List.map_cons, applyCoded]
      rw [applyCoded_map_fst f rest]

/-- **The gather is correct**, with the slots shifted by one — which is how the value records are
made to sort first within a block. -/
theorem applyCoded_of_perm_sorted_shift (v : List Bool) (layer : List LayerGate)
    (gathered : List (ℕ × ℕ × Bool))
    (hperm : gathered.Perm
      ((layerCoded layer).map fun r => (r.2.1 + 1, r.2.2, v.getD r.1 false)))
    (hsorted : gathered.Pairwise fun a b => a.1 < b.1) :
    applyCoded gathered = layer.map (LayerGate.eval v) := by
  have hT : ((layerCoded layer).map fun r => (r.2.1 + 1, r.2.2, v.getD r.1 false)).Pairwise
      fun a b => a.1 < b.1 := by
    refine List.pairwise_map.mpr ?_
    exact (pairwise_slot_layerCoded layer).imp fun h => by omega
  have heq : gathered = (layerCoded layer).map fun r => (r.2.1 + 1, r.2.2, v.getD r.1 false) :=
    eq_of_perm_of_pairwise_key_lt (fun t => t.1) hsorted hT hperm
  rw [heq]
  have hshift : ((layerCoded layer).map fun r => (r.2.1 + 1, r.2.2, v.getD r.1 false))
      = (((layerCoded layer).map fun r => (r.2.1, r.2.2, v.getD r.1 false)).map
          fun t => (t.1 + 1, t.2.1, t.2.2)) := by
    simp only [List.map_map, Function.comp_def]
  rw [hshift, applyCoded_map_fst (fun n => n + 1)]
  exact applyCoded_fill v id (fun _ => rfl) 0 layer

/-! ### 6. The pipeline -/

/-- The record a request becomes once its value has been fetched: the slot moves into the key
field, ready for the second sort. -/
def fillRec (w : ℕ) (v : List Bool) (r : ℕ × ℕ × ℕ) : List Bool :=
  mkRec3 w (r.2.1 + 1) (min r.1 v.length) r.2.2 (v.getD r.1 false)

/-- The two properties of a sorter the merged pipeline uses.  Unlike `SortsRecords3` the key
clause is needed at two prefix lengths — `2 * w` for the source sort, `w` for the slot sort — so it
is stated for every prefix. -/
structure SortsRecordsAt (sortBits : List Bool → List Bool) (w : ℕ) : Prop where
  /-- Sorting permutes the record list. -/
  perm : ∀ bits, (chunkRecords (3 * w + 1) (sortBits bits)).Perm (chunkRecords (3 * w + 1) bits)
  /-- Sorting orders the records by any high-order key prefix. -/
  key : ∀ (k : ℕ) (bits : List Bool), (chunkRecords (3 * w + 1) (sortBits bits)).Pairwise
    fun a b => recordVal (a.take k) ≤ recordVal (b.take k)

theorem sortsRecordsAt_radixSortList (w : ℕ) :
    SortsRecordsAt (radixSortList (3 * w + 1)) w where
  perm := fun bits => perm_radixSortList (by omega) bits
  key := fun k bits => pairwise_key_radixSortList (by omega) k bits

/-- **One layer, with the value vector merged into the first sort.**  This is the pipeline the
machine runs: emit value records and request records, sort by `(source, secondary)`, sweep carrying
one `Bool`, sort by slot, apply. -/
def layerMergedWith (sortBits : List Bool → List Bool) (w : ℕ) (v : List Bool)
    (layer : List LayerGate) : List Bool :=
  let e := (emitMerged w v layer).flatten
  let s₁ := sortBits e
  let f := (fetchStream w false (chunkRecords (3 * w + 1) s₁)).flatten
  let s₂ := sortBits f
  applyCoded ((chunkRecords (3 * w + 1) s₂).map (decodeBody w))

/-- The records the fetch pass writes are the requests, filled. -/
theorem fetchStream_perm {w : ℕ} {v : List Bool} {layer : List LayerGate}
    (hval : valueCode < 2 ^ w) (hslot : 2 * layer.length + 1 < 2 ^ w) (hv : v.length < 2 ^ w) :
    (fetchStream w false (canonMerged w v layer)).Perm
      ((layerCoded layer).map (fillRec w v)) := by
  rw [canonMerged,
    fetchStream_blocks hval hslot (List.range (v.length + 1)) (by
      intro s hs
      have := List.mem_range.mp hs
      omega) false]
  have hmap : ((List.range (v.length + 1)).flatMap fun s =>
      (requestsAt v layer s).map (fillRec w v))
      = ((List.range (v.length + 1)).flatMap (requestsAt v layer)).map (fillRec w v) := by
    rw [List.map_flatMap]
  rw [show (fun (s : ℕ) => (requestsAt v layer s).map fun r =>
      mkRec3 w (r.2.1 + 1) (min r.1 v.length) r.2.2 (v.getD r.1 false))
      = (fun (s : ℕ) => (requestsAt v layer s).map (fillRec w v)) from rfl, hmap]
  refine List.Perm.map _ ?_
  exact flatMap_filter_perm (fun r : ℕ × ℕ × ℕ => min r.1 v.length) (v.length + 1)
    (layerCoded layer) (clamped_lt v layer)

/-- Decoding a filled request. -/
theorem decodeBody_fillRec {w : ℕ} {v : List Bool} {layer : List LayerGate}
    (hslot : 2 * layer.length + 1 < 2 ^ w) (hval : valueCode < 2 ^ w)
    {r : ℕ × ℕ × ℕ} (hr : r ∈ layerCoded layer) :
    decodeBody w (fillRec w v r) = (r.2.1 + 1, r.2.2, v.getD r.1 false) := by
  have hb : r.2.1 + 1 < 2 ^ w := by
    have := slot_lt_of_mem_layerCoded layer r hr
    omega
  have hc : r.2.2 < 2 ^ w := by
    have := code_le_of_mem_layerCoded layer r hr
    simp only [valueCode] at hval
    omega
  simp only [decodeBody, fillRec, recField0_mkRec3 _ hb, recF2_mkRec3 _ hc, recVal3_mkRec3]

/-- **The merged pipeline computes the layer.**  For any sorter satisfying `SortsRecordsAt`, if
`v.length`, `2 * layer.length + 1` and `valueCode` are all below `2 ^ w`, then
`layerMergedWith` returns `layer.map (LayerGate.eval v)`. -/
theorem layerMergedWith_eq {sortBits : List Bool → List Bool} {w : ℕ}
    (hsort : SortsRecordsAt sortBits w) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length + 1 < 2 ^ w)
    (hval : valueCode < 2 ^ w) :
    layerMergedWith sortBits w v layer = layer.map (LayerGate.eval v) := by
  -- the emitted records
  have hemit_width : ∀ r ∈ emitMerged w v layer, r.length = 3 * w + 1 := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact length_mkRec3 _ _ _ _ _
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
      exact length_mkRec3 _ _ _ _ _
  have hchunk_e : chunkRecords (3 * w + 1) (emitMerged w v layer).flatten
      = emitMerged w v layer := chunkRecords_flatten (by omega) _ hemit_width
  set s₁ := sortBits (emitMerged w v layer).flatten with hs₁
  have hperm₁ : (chunkRecords (3 * w + 1) s₁).Perm (emitMerged w v layer) := by
    have h := hsort.perm (emitMerged w v layer).flatten
    rw [hchunk_e] at h
    rw [hs₁]
    exact h
  -- the first sort lands on the canonical order
  have hcanon_sorted := sorted_canonMerged (w := w) (v := v) (layer := layer) hv hslot
  have hperm_c : (chunkRecords (3 * w + 1) s₁).Perm (canonMerged w v layer) :=
    hperm₁.trans (canonMerged_perm w v layer).symm
  have hle₁ : (chunkRecords (3 * w + 1) s₁).Pairwise fun a b => keyOf w a ≤ keyOf w b := by
    rw [hs₁]; exact hsort.key (2 * w) _
  have hnodup₁ : (((chunkRecords (3 * w + 1) s₁).map (keyOf w))).Nodup := by
    refine (hperm_c.map (keyOf w)).nodup_iff.mpr ?_
    exact List.pairwise_map.mpr (hcanon_sorted.imp fun h => Nat.ne_of_lt h)
  have heq₁ : chunkRecords (3 * w + 1) s₁ = canonMerged w v layer :=
    eq_of_perm_of_pairwise_key_lt (keyOf w)
      (pairwise_lt_of_le_of_nodup (keyOf w) hle₁ hnodup₁) hcanon_sorted hperm_c
  -- the sweep
  rw [show layerMergedWith sortBits w v layer
      = applyCoded ((chunkRecords (3 * w + 1)
          (sortBits ((fetchStream w false (chunkRecords (3 * w + 1) s₁)).flatten))).map
          (decodeBody w)) from rfl, heq₁]
  set F := fetchStream w false (canonMerged w v layer) with hF
  have hFperm : F.Perm ((layerCoded layer).map (fillRec w v)) := by
    rw [hF]; exact fetchStream_perm hval hslot hv
  have hF_width : ∀ r ∈ F, r.length = 3 * w + 1 := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (hFperm.mem_iff.mp hr)
    exact length_mkRec3 _ _ _ _ _
  have hchunk_F : chunkRecords (3 * w + 1) F.flatten = F :=
    chunkRecords_flatten (by omega) _ hF_width
  set s₂ := sortBits F.flatten with hs₂
  have hperm₂ : (chunkRecords (3 * w + 1) s₂).Perm F := by
    have h := hsort.perm F.flatten
    rw [hchunk_F] at h
    rw [hs₂]
    exact h
  -- decode and apply
  set target : List (ℕ × ℕ × Bool) :=
    (layerCoded layer).map (fun r => (r.2.1 + 1, r.2.2, v.getD r.1 false)) with htarget
  have hdec : ((layerCoded layer).map (fillRec w v)).map (decodeBody w) = target := by
    rw [List.map_map, htarget]
    exact List.map_congr_left fun r hr => decodeBody_fillRec hslot hval hr
  have hperm : ((chunkRecords (3 * w + 1) s₂).map (decodeBody w)).Perm target := by
    refine List.Perm.trans (hperm₂.map (decodeBody w)) ?_
    rw [← hdec]
    exact hFperm.map _
  have hle₂ : ((chunkRecords (3 * w + 1) s₂).map (decodeBody w)).Pairwise
      fun a b => a.1 ≤ b.1 := by
    refine List.pairwise_map.mpr ?_
    rw [hs₂]
    exact hsort.key w _
  have htarget_lt : target.Pairwise fun a b => a.1 < b.1 := by
    rw [htarget]
    exact List.pairwise_map.mpr ((pairwise_slot_layerCoded layer).imp fun h => by omega)
  have hnodup₂ : (((chunkRecords (3 * w + 1) s₂).map (decodeBody w)).map
      fun t : ℕ × ℕ × Bool => t.1).Nodup := by
    refine (hperm.map (fun t : ℕ × ℕ × Bool => t.1)).nodup_iff.mpr ?_
    exact List.pairwise_map.mpr (htarget_lt.imp fun h => Nat.ne_of_lt h)
  exact applyCoded_of_perm_sorted_shift v layer _ hperm
    (pairwise_lt_of_le_of_nodup (fun t : ℕ × ℕ × Bool => t.1) hle₂ hnodup₂)

/-! ### 7. Through the radix sweep, at the run's width -/

/-- **One layer through the radix sort `radixSortList`**, with the value vector merged into the
first sort. -/
def layerMergedRadix (w : ℕ) (v : List Bool) (layer : List LayerGate) : List Bool :=
  layerMergedWith (radixSortList (3 * w + 1)) w v layer

/-- The merged pipeline through the radix sort computes the layer, under the width conditions of
`layerMergedWith_eq`. -/
theorem layerMergedRadix_eq (w : ℕ) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length + 1 < 2 ^ w) (hval : valueCode < 2 ^ w) :
    layerMergedRadix w v layer = layer.map (LayerGate.eval v) :=
  layerMergedWith_eq (sortsRecordsAt_radixSortList w) v layer hv hslot hval

theorem valueCode_lt_two_pow_bodyWidth (l : ℕ) : valueCode < 2 ^ bodyWidth l := by
  have h : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (l + 1)
  have hstep := two_pow_bodyWidth l
  simp only [valueCode]
  omega

theorem two_mul_succ_lt_two_pow_bodyWidth (l : ℕ) : 2 * l + 1 < 2 ^ bodyWidth l := by
  have h : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (l + 1)
  have hstep := two_pow_bodyWidth l
  omega

/-- **One width serves the whole run.**  If the encoded request has at most `l` bits, then for every
state `(layer :: rest, v)` the loop `layerStep` reaches from `(P, x)`, the merged pipeline at width
`bodyWidth l` computes `layer.map (LayerGate.eval v)`.  So the machine may fix its record width
from the request length alone. -/
theorem layerMergedWith_of_reachable {sortBits : List Bool → List Bool} {l : ℕ}
    (hsort : SortsRecordsAt sortBits (bodyWidth l))
    (P : LayeredProgram) (x : List Bool) (hl : (encodeRequest P x).length ≤ l)
    (k : ℕ) (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool)
    (hk : layerStep^[k] (P, x) = (layer :: rest, v)) :
    layerMergedWith sortBits (bodyWidth l) v layer = layer.map (LayerGate.eval v) := by
  have hpot := le_trans (layerPotential_le_length P x) hl
  have hsize : P.size ≤ l := by
    simp only [layerPotential] at hpot
    omega
  have hv : v.length ≤ l := by
    have h := layerStep_iterate_snd_length_le k P x
    rw [hk] at h
    simp only at h
    simp only [layerPotential] at hpot
    omega
  have hmem : layer ∈ P := by
    have h := layerStep_iterate_fst k P x
    rw [hk] at h
    have hd : layer ∈ P.drop k := by
      simp only at h
      rw [← h]
      simp
    exact List.mem_of_mem_drop hd
  have hlayer : 2 * layer.length + 1 < 2 ^ bodyWidth l := by
    have := length_le_size_of_mem hmem
    have h2 := two_mul_succ_lt_two_pow_bodyWidth l
    omega
  exact layerMergedWith_eq hsort v layer
    (lt_of_le_of_lt hv (lt_two_pow_bodyWidth l)) hlayer (valueCode_lt_two_pow_bodyWidth l)

end
end PCP.BGHSV05
