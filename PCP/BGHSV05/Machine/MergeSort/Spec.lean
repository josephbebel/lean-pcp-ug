import PCP.BGHSV05.Machine.MergeSort.Natural

/-!
# The list-level specification of the tape merge sort

A *record* is a block of `w` bits.  A bit string is deserialized into records by
`chunkRecords w`, which cuts it into consecutive `w`-bit blocks and right-pads a
short final block with `false`.  Records are ordered by `recordLe`, the
big-endian numeric value of the block.

Because a record's key is the whole block, `recordLe` is antisymmetric on
records of a common width, so "sort by key" and "stably sort by key" coincide:
records that compare equal are literally equal.  A caller who wants a key field
plus a payload should place the key in the high-order bits of the record; the
resulting order is then "by key, ties broken by payload", which is a stable sort
by key.

`tapeSortList w` is the function the Turing machine of
`PCP.BGHSV05.Machine.MergeSort.Assembly` computes.  It is expressed as a `natSort`, i.e. as
an iterate of the single-pass self-map `tapeSortPass w`, so that the machine's
loop structure and the specification share the same recursion.

## Main definitions

* `recordVal`, `recordLe` — big-endian value of a record and the induced order
* `padTo`, `chunkRecords` — deserialization into `w`-bit records
* `normalizeBits` — round-trip through `chunkRecords`, i.e. pad to a multiple of `w`
* `tapeSortPass` — one natural merge pass, acting on bit strings
* `tapeSortList` — the sorted bit string

## Main results

* `chunkRecords_flatten` — `chunkRecords` and `flatten` are inverse on `w`-wide record lists
* `chunkRecords_tapeSortList` — the output deserializes to the sorted record list
* `pairwise_key_tapeSortList` — the output is sorted by any high-order key prefix
* `pairwise_tapeSortList`, `perm_tapeSortList` — sortedness and permutation
* `tapeSortList_length`, `normalizeBits_length` — the output is `(#records) * w` bits
* `tapeSortPass_iterate_eq_tapeSortList` — `Nat.log 2 (l + 1) + 1` passes suffice
-/

namespace PCP.BGHSV05
section

/-! ### Records and their order -/

/-- The big-endian numeric value of a record. -/
def recordVal : List Bool → ℕ
  | [] => 0
  | b :: r => (if b then 2 ^ r.length else 0) + recordVal r

@[simp] theorem recordVal_nil : recordVal [] = 0 := rfl

@[simp] theorem recordVal_cons (b : Bool) (r : List Bool) :
    recordVal (b :: r) = (if b then 2 ^ r.length else 0) + recordVal r := rfl

/-- Records are ordered by their big-endian value. -/
def recordLe (a b : List Bool) : Bool := decide (recordVal a ≤ recordVal b)

@[simp] theorem recordLe_iff (a b : List Bool) :
    recordLe a b = true ↔ recordVal a ≤ recordVal b := by
  simp [recordLe]

/-- `recordLe` is transitive. -/
theorem recordLe_trans (a b c : List Bool) :
    recordLe a b = true → recordLe b c = true → recordLe a c = true := by
  simp only [recordLe_iff]
  exact le_trans

/-- `recordLe` is total. -/
theorem recordLe_total (a b : List Bool) : (recordLe a b || recordLe b a) = true := by
  rcases Nat.le_total (recordVal a) (recordVal b) with h | h <;> simp [recordLe, h]

/-! ### Keys are prefixes -/

/-- Concatenation shifts the high part by the width of the low part. -/
theorem recordVal_append (a b : List Bool) :
    recordVal (a ++ b) = recordVal a * 2 ^ b.length + recordVal b := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.cons_append, recordVal_cons, List.length_append, ih, Nat.add_mul]
    rw [Nat.pow_add]
    split <;> omega

/-- A record of width `n` has value below `2 ^ n`. -/
theorem recordVal_lt (a : List Bool) : recordVal a < 2 ^ a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [recordVal_cons, List.length_cons, Nat.pow_succ]
    have h : 0 < 2 ^ a.length := Nat.two_pow_pos a.length
    split <;> omega

/-- Splitting a record into a `k`-bit key and the remaining payload. -/
theorem recordVal_split (k : ℕ) (a : List Bool) :
    recordVal a =
      recordVal (a.take k) * 2 ^ (a.drop k).length + recordVal (a.drop k) := by
  conv_lhs => rw [← List.take_append_drop k a]
  exact recordVal_append _ _

/-- **The record order refines the key order.**  If `recordVal a ≤ recordVal b` for two records
of a common width, then their `k`-bit prefixes satisfy the same inequality.
So sorting records by their whole value sorts them by any key held in the
high-order bits, with ties broken by the payload — a stable sort by that key. -/
theorem recordVal_take_le_of_le {a b : List Bool} (hlen : a.length = b.length)
    (h : recordVal a ≤ recordVal b) (k : ℕ) :
    recordVal (a.take k) ≤ recordVal (b.take k) := by
  by_contra hcon
  rw [Nat.not_le] at hcon
  have hda : (a.drop k).length = (b.drop k).length := by
    simp only [List.length_drop, hlen]
  have hsa := recordVal_split k a
  have hsb := recordVal_split k b
  have hlt : recordVal (b.drop k) < 2 ^ (b.drop k).length := recordVal_lt _
  have hstep : (recordVal (b.take k) + 1) * 2 ^ (b.drop k).length ≤
      recordVal (a.take k) * 2 ^ (b.drop k).length :=
    Nat.mul_le_mul_right _ hcon
  rw [hda] at hsa
  rw [Nat.add_mul, Nat.one_mul] at hstep
  omega

/-! ### Deserialization into fixed-width records -/

/-- Right-pad `r` with `false` up to width `w`. -/
def padTo (w : ℕ) (r : List Bool) : List Bool := r ++ List.replicate (w - r.length) false

@[simp] theorem padTo_length_of_le {w : ℕ} {r : List Bool} (h : r.length ≤ w) :
    (padTo w r).length = w := by
  simp only [padTo, List.length_append, List.length_replicate]
  omega

@[simp] theorem padTo_eq_self {w : ℕ} {r : List Bool} (h : r.length = w) :
    padTo w r = r := by
  simp [padTo, h]

/-- Cut a bit string into consecutive `w`-bit records, right-padding a short
final block.  At width `0` there are no records. -/
def chunkRecords : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | _ + 1, [] => []
  | w + 1, b :: bs =>
      padTo (w + 1) ((b :: bs).take (w + 1)) :: chunkRecords (w + 1) ((b :: bs).drop (w + 1))
termination_by _ l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

@[simp] theorem chunkRecords_zero (bits : List Bool) : chunkRecords 0 bits = [] := by
  simp [chunkRecords]

@[simp] theorem chunkRecords_nil (w : ℕ) : chunkRecords w [] = [] := by
  cases w <;> simp [chunkRecords]

/-- The defining equation of `chunkRecords` at positive width. -/
theorem chunkRecords_eq_cons {w : ℕ} (hw : 0 < w) {bits : List Bool} (hbits : bits ≠ []) :
    chunkRecords w bits = padTo w (bits.take w) :: chunkRecords w (bits.drop w) := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  cases bits with
  | nil => exact absurd rfl hbits
  | cons b bs => simp [chunkRecords]

/-- Every record produced at positive width has exactly that width. -/
theorem length_of_mem_chunkRecords :
    ∀ (w : ℕ) (bits : List Bool), 0 < w → ∀ r ∈ chunkRecords w bits, r.length = w := by
  intro w bits
  induction w, bits using chunkRecords.induct with
  | case1 bits => intro hw; omega
  | case2 n => simp
  | case3 w b bs ih =>
    intro hw r hr
    rw [chunkRecords_eq_cons hw (by simp : (b :: bs) ≠ [])] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact padTo_length_of_le (by simp)
    · exact ih hw r hr

/-- Chunking is a left inverse of flattening on lists of `w`-wide records. -/
theorem chunkRecords_flatten {w : ℕ} (hw : 0 < w) :
    ∀ (rs : List (List Bool)), (∀ r ∈ rs, r.length = w) → chunkRecords w rs.flatten = rs := by
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro h
    have hr : r.length = w := h r (by simp)
    have hne : (r ++ rs.flatten) ≠ [] := by
      intro hcon
      have : r = [] := (List.append_eq_nil_iff.mp hcon).1
      rw [this] at hr
      simp at hr
      omega
    rw [List.flatten_cons, chunkRecords_eq_cons hw hne]
    have htake : (r ++ rs.flatten).take w = r := by
      rw [← hr]; exact List.take_left' rfl
    have hdrop : (r ++ rs.flatten).drop w = rs.flatten := by
      rw [← hr]; exact List.drop_left' rfl
    rw [htake, hdrop, padTo_eq_self hr, ih (fun s hs => h s (by simp [hs]))]

/-- There are never more records than bits. -/
theorem length_chunkRecords_le :
    ∀ (w : ℕ) (bits : List Bool), 0 < w → (chunkRecords w bits).length ≤ bits.length := by
  intro w bits
  induction w, bits using chunkRecords.induct with
  | case1 bits => simp
  | case2 n => simp
  | case3 w b bs ih =>
    intro hw
    rw [chunkRecords_eq_cons hw (by simp : (b :: bs) ≠ [])]
    have ih' := ih hw
    have hd : ((b :: bs).drop (w + 1)).length = bs.length - w := by
      simp only [List.length_drop, List.length_cons]; omega
    simp only [List.length_cons, Nat.succ_eq_add_one] at ih' hd ⊢
    omega

/-- Padding to a whole number of records adds fewer than `w` bits. -/
theorem length_chunkRecords_mul_lt :
    ∀ (w : ℕ) (bits : List Bool), 0 < w →
      (chunkRecords w bits).length * w < bits.length + w := by
  intro w bits
  induction w, bits using chunkRecords.induct with
  | case1 bits => simp
  | case2 n => simp
  | case3 w b bs ih =>
    intro _
    rw [chunkRecords_eq_cons (Nat.succ_pos w) (by simp : (b :: bs) ≠ [])]
    rcases Nat.lt_or_ge bs.length (w + 1) with hlt | hge
    · have hnil : (b :: bs).drop (w + 1) = [] :=
        List.drop_eq_nil_of_le (by simp only [List.length_cons]; omega)
      rw [hnil, chunkRecords_nil]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul,
        Nat.succ_eq_add_one]
      omega
    · have ih' := ih (Nat.succ_pos w)
      have hd : ((b :: bs).drop (w + 1)).length = bs.length - w := by
        simp only [List.length_drop, List.length_cons]; omega
      rw [hd] at ih'
      simp only [List.length_cons, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at ih' ⊢
      omega

/-- Padding to a whole number of records adds at most `w` bits. -/
theorem length_chunkRecords_mul_le (w : ℕ) (bits : List Bool) (hw : 0 < w) :
    (chunkRecords w bits).length * w ≤ bits.length + w :=
  Nat.le_of_lt (length_chunkRecords_mul_lt w bits hw)

/-- A list of `w`-wide records flattens to `rs.length * w` bits. -/
theorem length_flatten_uniform {w : ℕ} :
    ∀ (rs : List (List Bool)), (∀ r ∈ rs, r.length = w) →
      rs.flatten.length = rs.length * w := by
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro h
    rw [List.flatten_cons, List.length_append, h r (by simp),
      ih (fun s hs => h s (by simp [hs]))]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Pad a bit string up to a whole number of records. -/
def normalizeBits (w : ℕ) (bits : List Bool) : List Bool := (chunkRecords w bits).flatten

/-- Normalization is idempotent on the record decomposition. -/
theorem chunkRecords_normalizeBits {w : ℕ} (hw : 0 < w) (bits : List Bool) :
    chunkRecords w (normalizeBits w bits) = chunkRecords w bits :=
  chunkRecords_flatten hw _ (length_of_mem_chunkRecords w bits hw)

/-! ### One pass and the sorted result -/

/-- One natural merge pass, acting on serialized records.  This is the self-map
the machine's loop body computes. -/
def tapeSortPass (w : ℕ) (bits : List Bool) : List Bool :=
  (natPass recordLe (chunkRecords w bits)).flatten

/-- The sorted bit string: records of `bits`, sorted by their big-endian value,
reserialized. -/
def tapeSortList (w : ℕ) (bits : List Bool) : List Bool :=
  (natSort recordLe (chunkRecords w bits)).flatten

/-- Every record of a permutation of a `w`-wide record list is again `w` wide. -/
theorem length_of_mem_of_perm {w : ℕ} {rs ss : List (List Bool)} (hp : ss.Perm rs)
    (h : ∀ r ∈ rs, r.length = w) : ∀ r ∈ ss, r.length = w :=
  fun r hr => h r (hp.mem_iff.mp hr)

/-- One pass sends `w`-wide record lists to `w`-wide record lists. -/
theorem length_of_mem_natPass {w : ℕ} {rs : List (List Bool)}
    (h : ∀ r ∈ rs, r.length = w) : ∀ r ∈ natPass recordLe rs, r.length = w :=
  length_of_mem_of_perm (natPass_perm recordLe rs) h

/-- Iterating the bit-level pass tracks iterating the record-level pass. -/
theorem tapeSortPass_iterate {w : ℕ} (hw : 0 < w) (bits : List Bool) (k : ℕ) :
    (tapeSortPass w)^[k] (normalizeBits w bits) =
      ((natPass recordLe)^[k] (chunkRecords w bits)).flatten := by
  induction k generalizing bits with
  | zero => simp [normalizeBits]
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : tapeSortPass w (normalizeBits w bits) =
        normalizeBits w (natPass recordLe (chunkRecords w bits)).flatten := by
      rw [tapeSortPass, chunkRecords_normalizeBits hw, normalizeBits,
        chunkRecords_flatten hw _
          (length_of_mem_natPass (length_of_mem_chunkRecords w bits hw))]
    rw [h1, ih]
    rw [chunkRecords_flatten hw _
      (length_of_mem_natPass (length_of_mem_chunkRecords w bits hw))]

/-- Iterating one pass sends `w`-wide record lists to `w`-wide record lists. -/
theorem length_of_mem_natPass_iterate {w : ℕ} {rs : List (List Bool)} (k : ℕ)
    (h : ∀ r ∈ rs, r.length = w) : ∀ r ∈ (natPass recordLe)^[k] rs, r.length = w :=
  length_of_mem_of_perm (natPass_iterate_perm recordLe k rs) h

/-- **The first pass already normalizes**, so no separate padding pass is needed:
from the first application onwards, iterating the bit-level pass tracks
iterating the record-level pass exactly. -/
theorem tapeSortPass_iterate_succ {w : ℕ} (hw : 0 < w) (bits : List Bool) (k : ℕ) :
    (tapeSortPass w)^[k + 1] bits =
      ((natPass recordLe)^[k + 1] (chunkRecords w bits)).flatten := by
  induction k with
  | zero => simp [tapeSortPass]
  | succ k ih =>
    rw [Function.iterate_succ_apply' (f := tapeSortPass w), ih, tapeSortPass,
      chunkRecords_flatten hw _
        (length_of_mem_natPass_iterate (k + 1) (length_of_mem_chunkRecords w bits hw)),
      ← Function.iterate_succ_apply' (f := natPass recordLe)]

/-- Sorting is unaffected by normalizing the input first. -/
theorem tapeSortList_normalizeBits {w : ℕ} (hw : 0 < w) (bits : List Bool) :
    tapeSortList w (normalizeBits w bits) = tapeSortList w bits := by
  rw [tapeSortList, tapeSortList, chunkRecords_normalizeBits hw]

/-- **The output deserializes to the sorted record list.** -/
theorem chunkRecords_tapeSortList {w : ℕ} (hw : 0 < w) (bits : List Bool) :
    chunkRecords w (tapeSortList w bits) = natSort recordLe (chunkRecords w bits) :=
  chunkRecords_flatten hw _
    (length_of_mem_of_perm (natSort_perm recordLe _) (length_of_mem_chunkRecords w bits hw))

/-- **The records of the output are sorted.** -/
theorem pairwise_tapeSortList (w : ℕ) (bits : List Bool) :
    (natSort recordLe (chunkRecords w bits)).Pairwise
      (fun a b => recordLe a b = true) :=
  pairwise_natSort recordLe_trans recordLe_total _

/-- **The records of the output are sorted by their `k`-bit key prefix**, for
every `k`.  This is the form a caller with a key field plus a payload wants:
place the key in the high-order `k` bits of each record and the output is sorted
by key, with ties broken by payload — a stable sort by that key. -/
theorem pairwise_key_tapeSortList {w : ℕ} (hw : 0 < w) (k : ℕ) (bits : List Bool) :
    (natSort recordLe (chunkRecords w bits)).Pairwise
      (fun a b => recordVal (a.take k) ≤ recordVal (b.take k)) := by
  have hwidth : ∀ r ∈ natSort recordLe (chunkRecords w bits), r.length = w :=
    length_of_mem_of_perm (natSort_perm recordLe _) (length_of_mem_chunkRecords w bits hw)
  refine List.Pairwise.imp_of_mem ?_ (pairwise_tapeSortList w bits)
  intro a b ha hb hab
  exact recordVal_take_le_of_le ((hwidth a ha).trans (hwidth b hb).symm)
    ((recordLe_iff a b).mp hab) k

/-- **The records of the output are a permutation of the records of the input.** -/
theorem perm_tapeSortList (w : ℕ) (bits : List Bool) :
    (natSort recordLe (chunkRecords w bits)).Perm (chunkRecords w bits) :=
  natSort_perm recordLe _

/-- Sorting preserves the normalized length: both are `(number of records) * w`. -/
theorem tapeSortList_length {w : ℕ} (hw : 0 < w) (bits : List Bool) :
    (tapeSortList w bits).length = (chunkRecords w bits).length * w := by
  have hp := perm_tapeSortList w bits
  rw [tapeSortList,
    length_flatten_uniform _
      (length_of_mem_of_perm hp (length_of_mem_chunkRecords w bits hw)), hp.length_eq]

/-- Normalization pads the input to a whole number of records. -/
theorem normalizeBits_length {w : ℕ} (hw : 0 < w) (bits : List Bool) :
    (normalizeBits w bits).length = (chunkRecords w bits).length * w :=
  length_flatten_uniform _ (length_of_mem_chunkRecords w bits hw)

/-- Starting from the normalized input, `k ≥ Nat.log 2 (bits.length + 1) + 1` passes give
`tapeSortList w bits` (for `0 < w`). -/
theorem tapeSortPass_iterate_normalizeBits {w : ℕ} (hw : 0 < w) (bits : List Bool)
    {k : ℕ} (hk : Nat.log 2 (bits.length + 1) + 1 ≤ k) :
    (tapeSortPass w)^[k] (normalizeBits w bits) = tapeSortList w bits := by
  rw [tapeSortPass_iterate hw bits k, tapeSortList]
  congr 1
  refine natPass_iterate_eq_natSort recordLe_trans recordLe_total _ (le_trans ?_ hk)
  have hlen : (chunkRecords w bits).length ≤ bits.length + 1 := by
    have := length_chunkRecords_le w bits hw
    omega
  have := Nat.log_mono_right (b := 2) hlen
  omega

/-! ### The degenerate width `0` -/

/-- At width `0` there are no records, so one pass erases everything. -/
@[simp] theorem tapeSortPass_zero (bits : List Bool) : tapeSortPass 0 bits = [] := by
  simp [tapeSortPass, natPass]

/-- At width `0` the sorted string is empty. -/
@[simp] theorem tapeSortList_zero (bits : List Bool) : tapeSortList 0 bits = [] := by
  simp [tapeSortList, natSort]

/-! ### The identity the machine's loop needs -/

/-- **`Nat.log 2 (l + 1) + 1` passes on the raw input already sort**, at every
width including `0`: for `k ≥ Nat.log 2 (bits.length + 1) + 1`,
`(tapeSortPass w)^[k] bits = tapeSortList w bits`.  This identity turns the machine's loop
bound into the `O(log l)` pass count. -/
theorem tapeSortPass_iterate_eq_tapeSortList (w : ℕ) (bits : List Bool)
    {k : ℕ} (hk : Nat.log 2 (bits.length + 1) + 1 ≤ k) :
    (tapeSortPass w)^[k] bits = tapeSortList w bits := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [Function.iterate_succ_apply']
    simp
  · rw [tapeSortPass_iterate_succ hw bits j, tapeSortList]
    congr 1
    refine natPass_iterate_eq_natSort recordLe_trans recordLe_total _ (le_trans ?_ hk)
    have hlen : (chunkRecords w bits).length ≤ bits.length + 1 := by
      have := length_chunkRecords_le w bits hw
      omega
    have := Nat.log_mono_right (b := 2) hlen
    omega

/-- **One pass fixes the sorted string**, at every width including `0`.  This is
what lets the machine terminate its loop by testing "the pass changed nothing". -/
theorem tapeSortPass_tapeSortList (w : ℕ) (bits : List Bool) :
    tapeSortPass w (tapeSortList w bits) = tapeSortList w bits := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [tapeSortPass, chunkRecords_tapeSortList hw, tapeSortList]
    congr 1
    exact natPass_natSort recordLe_trans recordLe_total _

/-- One pass never lengthens by more than one record width, and iterating never
lengthens further.  This bounds the workspace the machine's loop needs. -/
theorem length_tapeSortPass_iterate_le (w : ℕ) (bits : List Bool) (k : ℕ) :
    ((tapeSortPass w)^[k] bits).length ≤ bits.length + w := by
  rcases k with _ | j
  · simp
  · rcases Nat.eq_zero_or_pos w with rfl | hw
    · rw [Function.iterate_succ_apply']; simp
    · rw [tapeSortPass_iterate_succ hw bits j,
        length_flatten_uniform _
          (length_of_mem_natPass_iterate (j + 1) (length_of_mem_chunkRecords w bits hw)),
        (natPass_iterate_perm recordLe (j + 1) (chunkRecords w bits)).length_eq]
      exact length_chunkRecords_mul_le w bits hw

end
end PCP.BGHSV05
