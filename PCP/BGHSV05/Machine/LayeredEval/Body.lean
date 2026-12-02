import PCP.BGHSV05.Machine.LayeredEval.Gather

/-!
# The per-layer body of the layered evaluator, at list level

One layer of the layered circuit evaluator (used in the running-time analysis for Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*) is computed
by a sorted gather.  `PCP.BGHSV05.Machine.LayeredEval.Gather` states the gather with records that
carry a source and a slot, and its final step (`applyPairs`) reads the gate opcodes from the layer
itself.

In this file each record also carries the gate's **opcode** as a third field, written by the
emit pass, which parses the gate anyway.  The apply pass then reads records only, and the layer
encoding is parsed exactly once, in the emit pass.

The record is `binBE w f₀ ++ binBE w f₁ ++ binBE w code ++ [value]`, read

* source-major (`f₀ = clamped source`, `f₁ = slot`) before the fetch, and
* slot-major (`f₀ = slot`, `f₁ = clamped source`) after it,

so in both sorts the key is the high-order `w` bits and `PCP.BGHSV05.pairwise_key_radixSortList`
applies.

The main result is `layerBodyWith_eq`: emit, sort by source, fetch, sort by slot, apply, with the
sorter used only through "its records permute and come out key-ordered" (`SortsRecords3`),
computes exactly `layer.map (LayerGate.eval v)`.  `layerBodyWith_of_reachable` shows that the
single width `bodyWidth l` serves every layer reached from a request of `l` bits.

## The list-level fetch

`layerBodyWith` maps `fetchBody w v` over the source-sorted records.  For each record,
`fetchBody` reads `v.getD (recField0 w r) false`, swaps the source and slot fields, and preserves
the opcode.  The second sort orders these completed records by slot before `applyCoded` evaluates
the gates.  This is a list-level specification, not a tape-level random-access implementation.

The machine pipeline assembled in `PCP.BGHSV05.Machine.LayeredEval.BodyChain` uses merged
value/request records and the streaming fetch in `PCP.BGHSV05.Machine.LayeredEval.Fetch`.
`PCP.BGHSV05.Machine.LayeredEval.Merged` supplies one value record
per position `j ≤ v.length`, with secondary key `0` and opcode `valueCode = 6`; requests use
secondary key `slot + 1`.  Sorting by the high-order `2 * w` bits groups requests after their
source's value record, including the clamped endpoint `j = v.length`.  The fetch carries one
`Bool`, updates it on value records, and drops those records while filling requests.  Its
correctness uses the sorted grouping, rather than the order-independent `map` used here; this
avoids comparing a binary source key with a tape cursor at a tape-supplied width.
-/

namespace PCP.BGHSV05
section

/-! ### 1. The gate opcode -/

/-- A gate's opcode: enough to apply it once its two argument values are known. -/
def gateCode : LayerGate → ℕ
  | .const b => if b then 1 else 0
  | .copy _ => 2
  | .neg _ => 3
  | .conj _ _ => 4
  | .excl _ _ => 5

/-- Apply an opcode to two argument values. -/
def applyCode : ℕ → Bool → Bool → Bool
  | 0, _, _ => false
  | 1, _, _ => true
  | 2, a, _ => a
  | 3, a, _ => !a
  | 4, a, b => a && b
  | _, a, b => a ^^ b

theorem applyCode_gateCode (g : LayerGate) (a b : Bool) :
    applyCode (gateCode g) a b = g.applyArgs a b := by
  cases g with
  | const c => cases c <;> rfl
  | copy _ => rfl
  | neg _ => rfl
  | conj _ _ => rfl
  | excl _ _ => rfl

theorem gateCode_le (g : LayerGate) : gateCode g ≤ 5 := by
  cases g with
  | const c => cases c <;> simp [gateCode]
  | copy _ => simp [gateCode]
  | neg _ => simp [gateCode]
  | conj _ _ => simp [gateCode]
  | excl _ _ => simp [gateCode]

/-! ### 2. The coded request list -/

/-- The gather requests of a layer, each carrying its gate's opcode: two per gate, numbering slots
from `2 * k`. -/
def layerCodedFrom : ℕ → List LayerGate → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | k, g :: gs =>
      (g.args.1, 2 * k, gateCode g) :: (g.args.2, 2 * k + 1, gateCode g)
        :: layerCodedFrom (k + 1) gs

/-- The coded gather requests of a layer. -/
def layerCoded (layer : List LayerGate) : List (ℕ × ℕ × ℕ) := layerCodedFrom 0 layer

@[simp] theorem layerCodedFrom_nil (k : ℕ) : layerCodedFrom k [] = [] := rfl

@[simp] theorem layerCodedFrom_cons (k : ℕ) (g : LayerGate) (gs : List LayerGate) :
    layerCodedFrom k (g :: gs)
      = (g.args.1, 2 * k, gateCode g) :: (g.args.2, 2 * k + 1, gateCode g)
        :: layerCodedFrom (k + 1) gs := rfl

theorem length_layerCodedFrom (k : ℕ) (gs : List LayerGate) :
    (layerCodedFrom k gs).length = 2 * gs.length := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih => simp [ih (k + 1)]; omega

/-- Every slot emitted from index `k` onwards is at least `2 * k`. -/
theorem le_slot_of_mem_layerCodedFrom (k : ℕ) (gs : List LayerGate) :
    ∀ r ∈ layerCodedFrom k gs, 2 * k ≤ r.2.1 := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih =>
      intro r hr
      rcases List.mem_cons.mp hr with h | hr
      · subst h; dsimp only; omega
      rcases List.mem_cons.mp hr with h | hr
      · subst h; dsimp only; omega
      · have := ih (k + 1) r hr; omega

/-- Every slot is below `2 * (k + #gates)`. -/
theorem slot_lt_of_mem_layerCodedFrom (k : ℕ) (gs : List LayerGate) :
    ∀ r ∈ layerCodedFrom k gs, r.2.1 < 2 * (k + gs.length) := by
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

theorem slot_lt_of_mem_layerCoded (layer : List LayerGate) :
    ∀ r ∈ layerCoded layer, r.2.1 < 2 * layer.length := by
  intro r hr
  have := slot_lt_of_mem_layerCodedFrom 0 layer r hr
  omega

/-- The opcode of every request is at most `5`. -/
theorem code_le_of_mem_layerCodedFrom (k : ℕ) (gs : List LayerGate) :
    ∀ r ∈ layerCodedFrom k gs, r.2.2 ≤ 5 := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih =>
      intro r hr
      rcases List.mem_cons.mp hr with h | hr
      · subst h; exact gateCode_le g
      rcases List.mem_cons.mp hr with h | hr
      · subst h; exact gateCode_le g
      · exact ih (k + 1) r hr

theorem code_le_of_mem_layerCoded (layer : List LayerGate) :
    ∀ r ∈ layerCoded layer, r.2.2 ≤ 5 :=
  code_le_of_mem_layerCodedFrom 0 layer

/-- **The coded requests come out slot-sorted**, strictly: two records never share a slot. -/
theorem pairwise_slot_layerCodedFrom (k : ℕ) (gs : List LayerGate) :
    (layerCodedFrom k gs).Pairwise fun a b => a.2.1 < b.2.1 := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih =>
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (ih (k + 1)))
      · intro b hb
        rcases List.mem_cons.mp hb with h | hb
        · subst h; dsimp only; omega
        · have := le_slot_of_mem_layerCodedFrom (k + 1) gs b hb
          dsimp only; omega
      · intro b hb
        have := le_slot_of_mem_layerCodedFrom (k + 1) gs b hb
        dsimp only; omega

theorem pairwise_slot_layerCoded (layer : List LayerGate) :
    (layerCoded layer).Pairwise fun a b => a.2.1 < b.2.1 :=
  pairwise_slot_layerCodedFrom 0 layer

/-! ### 3. Applying the gathered records

The apply pass reads `(slot, code, value)` triples only — no layer. -/

/-- Apply the gathered records two at a time, taking each pair's opcode from its first record. -/
def applyCoded : List (ℕ × ℕ × Bool) → List Bool
  | (_, cd, a) :: (_, _, b) :: rest => applyCode cd a b :: applyCoded rest
  | _ => []

/-- **The filled coded requests evaluate the layer**: filling each request from its source
(through any relabelling `s` that reads the same values) and applying them in pairs gives
`gs.map (LayerGate.eval v)`. -/
theorem applyCoded_fill (v : List Bool) (s : ℕ → ℕ)
    (hs : ∀ i, v.getD (s i) false = v.getD i false) (k : ℕ) (gs : List LayerGate) :
    applyCoded ((layerCodedFrom k gs).map fun r => (r.2.1, r.2.2, v.getD (s r.1) false))
      = gs.map (LayerGate.eval v) := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
      simp only [layerCodedFrom_cons, List.map_cons, applyCoded, List.map_cons]
      rw [ih (k + 1), hs, hs, applyCode_gateCode, ← LayerGate.eval_eq_applyArgs]

/-! ### 4. The composite -/

/-- **The gather is correct.**  Any slot-sorted permutation of the filled coded requests, applied,
is exactly the layer's output.  The machine's sorts may reorder freely and its fetch may relabel
the source field, provided the relabelling fetches the same value — which clamping does. -/
theorem applyCoded_of_perm_sorted (v : List Bool) (layer : List LayerGate) (s : ℕ → ℕ)
    (hs : ∀ i, v.getD (s i) false = v.getD i false)
    (gathered : List (ℕ × ℕ × Bool))
    (hperm : gathered.Perm
      ((layerCoded layer).map fun r => (r.2.1, r.2.2, v.getD (s r.1) false)))
    (hsorted : gathered.Pairwise fun a b => a.1 < b.1) :
    applyCoded gathered = layer.map (LayerGate.eval v) := by
  have hT : ((layerCoded layer).map fun r => (r.2.1, r.2.2, v.getD (s r.1) false)).Pairwise
      fun a b => a.1 < b.1 := List.pairwise_map.mpr (pairwise_slot_layerCoded layer)
  have heq : gathered = (layerCoded layer).map fun r => (r.2.1, r.2.2, v.getD (s r.1) false) :=
    eq_of_perm_of_pairwise_key_lt (fun t => t.1) hsorted hT hperm
  rw [heq]
  exact applyCoded_fill v s hs 0 layer

/-! ### 5. The three-field record -/

/-- A body record: two `w`-bit key fields, the opcode, and the value bit. -/
def mkRec3 (w a b cd : ℕ) (val : Bool) : List Bool :=
  binBE w a ++ binBE w b ++ binBE w cd ++ [val]

/-- The opcode field. -/
def recF2 (w : ℕ) (r : List Bool) : ℕ := recordVal ((r.drop (2 * w)).take w)

/-- The value bit. -/
def recVal3 (w : ℕ) (r : List Bool) : Bool := r.getD (3 * w) false

@[simp] theorem length_mkRec3 (w a b cd : ℕ) (val : Bool) :
    (mkRec3 w a b cd val).length = 3 * w + 1 := by
  simp only [mkRec3, List.length_append, length_binBE, List.length_cons, List.length_nil]
  omega

@[simp] theorem recField0_mkRec3 {w a b cd : ℕ} (val : Bool) (ha : a < 2 ^ w) :
    recField0 w (mkRec3 w a b cd val) = a := by
  simp only [recField0, mkRec3, List.append_assoc]
  rw [List.take_left' (by simp)]
  exact recordVal_binBE w a ha

@[simp] theorem recField1_mkRec3 {w a b cd : ℕ} (val : Bool) (hb : b < 2 ^ w) :
    recField1 w (mkRec3 w a b cd val) = b := by
  simp only [recField1, mkRec3, List.append_assoc]
  rw [List.drop_left' (by simp), List.take_left' (by simp)]
  exact recordVal_binBE w b hb

@[simp] theorem recF2_mkRec3 {w a b cd : ℕ} (val : Bool) (hcd : cd < 2 ^ w) :
    recF2 w (mkRec3 w a b cd val) = cd := by
  have hsplit : mkRec3 w a b cd val = (binBE w a ++ binBE w b) ++ (binBE w cd ++ [val]) := by
    simp only [mkRec3, List.append_assoc]
  rw [recF2, hsplit, List.drop_left' (by simp; omega), List.take_left' (by simp)]
  exact recordVal_binBE w cd hcd

@[simp] theorem recVal3_mkRec3 (w a b cd : ℕ) (val : Bool) :
    recVal3 w (mkRec3 w a b cd val) = val := by
  have hsplit : mkRec3 w a b cd val = (binBE w a ++ binBE w b ++ binBE w cd) ++ [val] := by
    simp only [mkRec3, List.append_assoc]
  rw [recVal3, hsplit, List.getD_eq_getElem (hn := by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  simp

/-! ### 6. The three passes -/

/-- **Emit.**  Two records per gate, carrying the clamped source, the slot and the gate's opcode,
with an unset value bit. -/
def emitBody (w m : ℕ) (layer : List LayerGate) : List (List Bool) :=
  (layerCoded layer).map fun r => mkRec3 w (min r.1 m) r.2.1 r.2.2 false

/-- **Fetch.**  Fill the value bit from the record's own source and swap the two key fields, so
that the slot becomes the key of the second sort.  The opcode rides along untouched. -/
def fetchBody (w : ℕ) (v : List Bool) (r : List Bool) : List Bool :=
  mkRec3 w (recField1 w r) (recField0 w r) (recF2 w r) (v.getD (recField0 w r) false)

/-- **Decode.**  Read a slot-major record back as a `(slot, code, value)` triple — no source, and
no layer. -/
def decodeBody (w : ℕ) (r : List Bool) : ℕ × ℕ × Bool :=
  (recField0 w r, recF2 w r, recVal3 w r)

@[simp] theorem length_fetchBody (w : ℕ) (v r : List Bool) :
    (fetchBody w v r).length = 3 * w + 1 := length_mkRec3 _ _ _ _ _

/-! ### 7. The pipeline -/

/-- The two properties of a sorter the body uses, at the body's record width. -/
structure SortsRecords3 (sortBits : List Bool → List Bool) (w : ℕ) : Prop where
  /-- Sorting permutes the record list. -/
  perm : ∀ bits, (chunkRecords (3 * w + 1) (sortBits bits)).Perm
    (chunkRecords (3 * w + 1) bits)
  /-- Sorting orders the records by their high-order `w`-bit key. -/
  key : ∀ bits, (chunkRecords (3 * w + 1) (sortBits bits)).Pairwise
    fun a b => recordVal (a.take w) ≤ recordVal (b.take w)

/-- **The radix sweep sorts body records.** -/
theorem sortsRecords3_radixSortList (w : ℕ) :
    SortsRecords3 (radixSortList (3 * w + 1)) w where
  perm := fun bits => perm_radixSortList (by omega) bits
  key := fun bits => pairwise_key_radixSortList (by omega) w bits

/-- **One layer, as a bit-string pipeline**: emit, sort by source, fetch, sort by slot, apply. -/
def layerBodyWith (sortBits : List Bool → List Bool) (w : ℕ) (v : List Bool)
    (layer : List LayerGate) : List Bool :=
  let e := (emitBody w v.length layer).flatten
  let s₁ := sortBits e
  let f := ((chunkRecords (3 * w + 1) s₁).map (fetchBody w v)).flatten
  let s₂ := sortBits f
  applyCoded ((chunkRecords (3 * w + 1) s₂).map (decodeBody w))

/-- The records of a flattened uniform-width record list are that list. -/
private theorem chunk_flatten_rec3 (w : ℕ) (rs : List (List Bool))
    (h : ∀ r ∈ rs, r.length = 3 * w + 1) :
    chunkRecords (3 * w + 1) rs.flatten = rs :=
  chunkRecords_flatten (by omega) rs h

/-- **The pipeline computes the layer.**  `w` must be wide enough to name every value position,
every slot and every opcode. -/
theorem layerBodyWith_eq {sortBits : List Bool → List Bool} {w : ℕ}
    (hsort : SortsRecords3 sortBits w) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length ≤ 2 ^ w) (hcode : 5 < 2 ^ w) :
    layerBodyWith sortBits w v layer = layer.map (LayerGate.eval v) := by
  have hemit_width : ∀ r ∈ emitBody w v.length layer, r.length = 3 * w + 1 := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact length_mkRec3 _ _ _ _ _
  have hchunk_e : chunkRecords (3 * w + 1) (emitBody w v.length layer).flatten
      = emitBody w v.length layer := chunk_flatten_rec3 w _ hemit_width
  set s₁ := sortBits (emitBody w v.length layer).flatten with hs₁
  have hperm₁ : (chunkRecords (3 * w + 1) s₁).Perm (emitBody w v.length layer) := by
    have h := hsort.perm (emitBody w v.length layer).flatten
    rw [hchunk_e] at h
    rw [hs₁]
    exact h
  set f := ((chunkRecords (3 * w + 1) s₁).map (fetchBody w v)).flatten with hf
  have hfetch_width : ∀ r ∈ (chunkRecords (3 * w + 1) s₁).map (fetchBody w v),
      r.length = 3 * w + 1 := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact length_fetchBody _ _ _
  have hchunk_f : chunkRecords (3 * w + 1) f
      = (chunkRecords (3 * w + 1) s₁).map (fetchBody w v) := chunk_flatten_rec3 w _ hfetch_width
  set s₂ := sortBits f with hs₂
  have hperm₂ : (chunkRecords (3 * w + 1) s₂).Perm
      ((chunkRecords (3 * w + 1) s₁).map (fetchBody w v)) := by
    have h := hsort.perm f
    rw [hchunk_f] at h
    rw [hs₂]
    exact h
  set target : List (ℕ × ℕ × Bool) := (layerCoded layer).map
    fun r => (r.2.1, r.2.2, v.getD (min r.1 v.length) false) with htarget
  have hstep : ∀ r ∈ layerCoded layer,
      decodeBody w (fetchBody w v (mkRec3 w (min r.1 v.length) r.2.1 r.2.2 false))
        = (r.2.1, r.2.2, v.getD (min r.1 v.length) false) := by
    intro r hr
    have hsrc : min r.1 v.length < 2 ^ w := lt_of_le_of_lt (Nat.min_le_right _ _) hv
    have hslt : r.2.1 < 2 ^ w := lt_of_lt_of_le (slot_lt_of_mem_layerCoded layer r hr) hslot
    have hcd : r.2.2 < 2 ^ w := lt_of_le_of_lt (code_le_of_mem_layerCoded layer r hr) hcode
    simp only [fetchBody, decodeBody, recField0_mkRec3 _ hsrc, recField1_mkRec3 _ hslt,
      recF2_mkRec3 _ hcd, recVal3_mkRec3]
    rw [recField0_mkRec3 _ hslt]
  have hemit_decode : (emitBody w v.length layer).map
      (fun r => decodeBody w (fetchBody w v r)) = target := by
    simp only [htarget, emitBody, List.map_map, Function.comp_def]
    exact List.map_congr_left fun r hr => hstep r hr
  have hperm : ((chunkRecords (3 * w + 1) s₂).map (decodeBody w)).Perm target := by
    refine List.Perm.trans (hperm₂.map (decodeBody w)) ?_
    rw [List.map_map, ← hemit_decode]
    exact hperm₁.map _
  have hle : ((chunkRecords (3 * w + 1) s₂).map (decodeBody w)).Pairwise
      fun a b => a.1 ≤ b.1 := by
    refine List.pairwise_map.mpr ?_
    rw [hs₂]
    exact hsort.key f
  have htarget_lt : target.Pairwise fun a b => a.1 < b.1 :=
    List.pairwise_map.mpr (pairwise_slot_layerCoded layer)
  have hnodup : (((chunkRecords (3 * w + 1) s₂).map (decodeBody w)).map
      fun t : ℕ × ℕ × Bool => t.1).Nodup := by
    refine (hperm.map (fun t : ℕ × ℕ × Bool => t.1)).nodup_iff.mpr ?_
    exact List.pairwise_map.mpr (htarget_lt.imp fun h => Nat.ne_of_lt h)
  have hlt : ((chunkRecords (3 * w + 1) s₂).map (decodeBody w)).Pairwise
      fun a b => a.1 < b.1 :=
    pairwise_lt_of_le_of_nodup (fun t : ℕ × ℕ × Bool => t.1) hle hnodup
  exact applyCoded_of_perm_sorted v layer (fun i => min i v.length)
    (getD_min_length v) _ hperm hlt

/-- **One layer, as a bit-string pipeline** through the radix sweep. -/
def layerBodyRadix (w : ℕ) (v : List Bool) (layer : List LayerGate) : List Bool :=
  layerBodyWith (radixSortList (3 * w + 1)) w v layer

theorem layerBodyRadix_eq (w : ℕ) (v : List Bool) (layer : List LayerGate)
    (hv : v.length < 2 ^ w) (hslot : 2 * layer.length ≤ 2 ^ w) (hcode : 5 < 2 ^ w) :
    layerBodyRadix w v layer = layer.map (LayerGate.eval v) :=
  layerBodyWith_eq (sortsRecords3_radixSortList w) v layer hv hslot hcode

/-! ### 8. One width serves the whole run

The opcode field must hold `5`, which takes one bit more than `gatherWidth`, so the body fixes its
width at `bodyWidth l`, three bits above `Nat.log 2 (l + 1)`. -/

/-- The field width the evaluator uses on a request of `l` bits. -/
def bodyWidth (l : ℕ) : ℕ := Nat.log 2 (l + 1) + 3

/-- The body width's power of two, unfolded once. -/
theorem two_pow_bodyWidth (l : ℕ) :
    (2 : ℕ) ^ bodyWidth l = 4 * 2 ^ (Nat.log 2 (l + 1) + 1) := by
  rw [bodyWidth, show Nat.log 2 (l + 1) + 3 = (Nat.log 2 (l + 1) + 1) + 2 from rfl,
    Nat.pow_succ, Nat.pow_succ]
  ring

theorem lt_two_pow_bodyWidth (l : ℕ) : l < 2 ^ bodyWidth l := by
  have h : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (l + 1)
  have hstep := two_pow_bodyWidth l
  omega

theorem two_mul_le_two_pow_bodyWidth (l : ℕ) : 2 * l ≤ 2 ^ bodyWidth l := by
  have h : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (l + 1)
  have hstep := two_pow_bodyWidth l
  omega

theorem five_lt_two_pow_bodyWidth (l : ℕ) : 5 < 2 ^ bodyWidth l := by
  have h : l + 1 < 2 ^ (Nat.log 2 (l + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (l + 1)
  have hstep := two_pow_bodyWidth l
  omega

/-- **One width serves the whole run.**  Every state the evaluator's loop reaches from a request of
at most `l` bits is served by `bodyWidth l`, so the machine may fix its record width from the
request length alone. -/
theorem layerBodyWith_of_reachable {sortBits : List Bool → List Bool} {l : ℕ}
    (hsort : SortsRecords3 sortBits (bodyWidth l))
    (P : LayeredProgram) (x : List Bool) (hl : (encodeRequest P x).length ≤ l)
    (k : ℕ) (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool)
    (hk : layerStep^[k] (P, x) = (layer :: rest, v)) :
    layerBodyWith sortBits (bodyWidth l) v layer = layer.map (LayerGate.eval v) := by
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
  have hlayer : 2 * layer.length ≤ 2 ^ bodyWidth l := by
    have := length_le_size_of_mem hmem
    have h2 := two_mul_le_two_pow_bodyWidth l
    omega
  exact layerBodyWith_eq hsort v layer
    (lt_of_le_of_lt hv (lt_two_pow_bodyWidth l)) hlayer (five_lt_two_pow_bodyWidth l)

end
end PCP.BGHSV05
