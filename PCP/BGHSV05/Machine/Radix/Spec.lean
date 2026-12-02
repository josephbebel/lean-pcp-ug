import PCP.BGHSV05.Machine.MergeSort.Spec
import Mathlib.Data.List.GetD

/-!
# LSD radix sort on fixed-width records, at list level

The sorted gather of the layered evaluator (`PCP.BGHSV05.Machine.LayeredEval.Gather`) sorts
records whose fields must name value positions up to the request length, so a record is
`Θ(log l)` bits wide: the width is *not* a constant.  That rules out
`PCP.BGHSV05.exists_tapeMergeSortTM`, which is a separate machine for each width — its comparator
`PCP.BGHSV05.compareRecordsTM i₁ i₂ w` carries the width in its state set, `Q := CmpPhase w`.

A least-significant-digit (LSD) radix sweep has no comparator at all, and hence no width in any
state set.  Sorting `W`-bit records takes `W` passes; pass `j` routes each record by its bit at
position `W - 1 - j` — a position named by a counter tape — into a "zero" tape and a "one" tape,
and concatenates them.  Each pass is one linear sweep, so `W = Θ(log l)` passes cost
`O(l log l)`, better than the merge sort's `O(l log² l)`.

This file proves the list-level facts about that sweep, independently of the machine: `bitPass`
is the stable one-bit partition, `radixPasses` iterates it, and `radixSortList` is the bit-string
function the machine `radixTM` computes.  `perm_radixSortList` and `pairwise_radixSortList` say
the output records are a sorted permutation of the input records; they give
`PCP.BGHSV05.sortsRecords_radixSortList`, so the sorted gather can use this sorter.

The main lemma is `pairwise_lowKey_radixPasses`: after `k` passes the records are sorted by the
value of their low `k` bits.  Its induction step says that a one-bit stable partition of a list
sorted by its low `k` bits is sorted by its low `k + 1` bits, because
`lowKey W (k + 1) r = (bit) * 2 ^ k + lowKey W k r` and `lowKey W k r < 2 ^ k`.
-/

namespace PCP.BGHSV05
section

/-! ### 1. The low-order key -/

/-- The value of the low `k` bits of a `W`-wide record. -/
def lowKey (W k : ℕ) (r : List Bool) : ℕ := recordVal (r.drop (W - k))

@[simp] theorem lowKey_zero (W : ℕ) {r : List Bool} (hr : r.length = W) :
    lowKey W 0 r = 0 := by
  simp only [lowKey, Nat.sub_zero]
  rw [List.drop_eq_nil_of_le (by omega)]
  rfl

@[simp] theorem lowKey_self (W : ℕ) (r : List Bool) : lowKey W W r = recordVal r := by
  simp [lowKey]

/-- The low `k` bits of a `W`-wide record hold a value below `2 ^ k`. -/
theorem lowKey_lt {W k : ℕ} (hk : k ≤ W) {r : List Bool} (hr : r.length = W) :
    lowKey W k r < 2 ^ k := by
  have h := recordVal_lt (r.drop (W - k))
  have hlen : (r.drop (W - k)).length = k := by
    simp only [List.length_drop, hr]; omega
  rw [hlen] at h
  exact h

/-- **Peeling one bit off the low-order key.**  The `(k+1)`-st lowest bit of a `W`-wide record sits
at position `W - (k + 1)`, and contributes `2 ^ k`. -/
theorem lowKey_succ {W k : ℕ} (hk : k + 1 ≤ W) {r : List Bool} (hr : r.length = W) :
    lowKey W (k + 1) r
      = (if r.getD (W - (k + 1)) false then 2 ^ k else 0) + lowKey W k r := by
  have hi : W - (k + 1) < r.length := by omega
  have hdrop : r.drop (W - (k + 1)) = r[W - (k + 1)] :: r.drop (W - (k + 1) + 1) :=
    List.drop_eq_getElem_cons hi
  have hnext : W - (k + 1) + 1 = W - k := by omega
  have hlen : (r.drop (W - k)).length = k := by
    simp only [List.length_drop, hr]; omega
  have hget : r.getD (W - (k + 1)) false = r[W - (k + 1)] := List.getD_eq_getElem r false hi
  simp only [lowKey, hdrop, hnext, recordVal_cons, hlen, hget]

/-- A record whose `(k+1)`-st lowest bit is clear has the same key as before. -/
theorem lowKey_succ_false {W k : ℕ} (hk : k + 1 ≤ W) {r : List Bool} (hr : r.length = W)
    (hb : r.getD (W - (k + 1)) false = false) : lowKey W (k + 1) r = lowKey W k r := by
  rw [lowKey_succ hk hr, hb]
  simp

/-- A record whose `(k+1)`-st lowest bit is set has its key raised by `2 ^ k`. -/
theorem lowKey_succ_true {W k : ℕ} (hk : k + 1 ≤ W) {r : List Bool} (hr : r.length = W)
    (hb : r.getD (W - (k + 1)) false = true) : lowKey W (k + 1) r = 2 ^ k + lowKey W k r := by
  rw [lowKey_succ hk hr, hb]
  simp

/-! ### 2. One stable one-bit partition -/

/-- **One radix pass.**  Records whose bit at position `i` is `false` come first, each group in its
original order: this is the "zero tape, then one tape" sweep, and it is stable by construction. -/
def bitPass (i : ℕ) (rs : List (List Bool)) : List (List Bool) :=
  rs.filter (fun r => !r.getD i false) ++ rs.filter (fun r => r.getD i false)

theorem bitPass_perm (i : ℕ) (rs : List (List Bool)) : (bitPass i rs).Perm rs := by
  have h := List.filter_append_perm (fun r : List Bool => !r.getD i false) rs
  simpa [bitPass] using h

theorem mem_bitPass {i : ℕ} {rs : List (List Bool)} {r : List Bool} :
    r ∈ bitPass i rs ↔ r ∈ rs := (bitPass_perm i rs).mem_iff

/-- **The induction step.**  A one-bit partition of a list sorted by its low `k` bits is sorted by
its low `k + 1` bits. -/
theorem pairwise_lowKey_bitPass {W k : ℕ} (hk : k + 1 ≤ W) {rs : List (List Bool)}
    (hw : ∀ r ∈ rs, r.length = W)
    (h : rs.Pairwise fun a b => lowKey W k a ≤ lowKey W k b) :
    (bitPass (W - (k + 1)) rs).Pairwise fun a b => lowKey W (k + 1) a ≤ lowKey W (k + 1) b := by
  set i := W - (k + 1) with hi
  set A := rs.filter (fun r => !r.getD i false) with hA
  set B := rs.filter (fun r => r.getD i false) with hB
  have hAmem : ∀ r ∈ A, r ∈ rs ∧ r.getD i false = false := by
    intro r hr
    have := List.mem_filter.mp (hA ▸ hr)
    exact ⟨this.1, by simpa using this.2⟩
  have hBmem : ∀ r ∈ B, r ∈ rs ∧ r.getD i false = true := by
    intro r hr
    have := List.mem_filter.mp (hB ▸ hr)
    exact ⟨this.1, by simpa using this.2⟩
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ ((h.filter _ : A.Pairwise _))
    intro a b ha hb hab
    rw [lowKey_succ_false hk (hw a (hAmem a ha).1) (hAmem a ha).2,
      lowKey_succ_false hk (hw b (hAmem b hb).1) (hAmem b hb).2]
    exact hab
  · refine List.Pairwise.imp_of_mem ?_ ((h.filter _ : B.Pairwise _))
    intro a b ha hb hab
    rw [lowKey_succ_true hk (hw a (hBmem a ha).1) (hBmem a ha).2,
      lowKey_succ_true hk (hw b (hBmem b hb).1) (hBmem b hb).2]
    omega
  · intro a ha b hb
    rw [lowKey_succ_false hk (hw a (hAmem a ha).1) (hAmem a ha).2,
      lowKey_succ_true hk (hw b (hBmem b hb).1) (hBmem b hb).2]
    have hlt : lowKey W k a < 2 ^ k := lowKey_lt (by omega) (hw a (hAmem a ha).1)
    omega

/-! ### 3. The passes -/

/-- `k` least-significant-digit passes over `W`-wide records: the pass applied to the result of
`j` passes routes on bit `W - (j + 1)`. -/
def radixPasses (W : ℕ) : ℕ → List (List Bool) → List (List Bool)
  | 0, rs => rs
  | k + 1, rs => bitPass (W - (k + 1)) (radixPasses W k rs)

@[simp] theorem radixPasses_zero (W : ℕ) (rs : List (List Bool)) :
    radixPasses W 0 rs = rs := rfl

@[simp] theorem radixPasses_succ (W k : ℕ) (rs : List (List Bool)) :
    radixPasses W (k + 1) rs = bitPass (W - (k + 1)) (radixPasses W k rs) := rfl

theorem perm_radixPasses (W k : ℕ) (rs : List (List Bool)) :
    (radixPasses W k rs).Perm rs := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (bitPass_perm _ _).trans ih

/-- **After `k` passes the records are sorted by their low `k` bits**, for `k ≤ W` and records
of width `W`. -/
theorem pairwise_lowKey_radixPasses (W : ℕ) {rs : List (List Bool)}
    (hw : ∀ r ∈ rs, r.length = W) :
    ∀ k, k ≤ W → (radixPasses W k rs).Pairwise fun a b => lowKey W k a ≤ lowKey W k b := by
  intro k
  induction k with
  | zero =>
      intro _
      refine List.pairwise_of_forall_mem_list ?_
      intro a ha b hb
      rw [lowKey_zero W (hw a ((perm_radixPasses W 0 rs).mem_iff.mp ha)),
        lowKey_zero W (hw b ((perm_radixPasses W 0 rs).mem_iff.mp hb))]
  | succ k ih =>
      intro hk
      refine pairwise_lowKey_bitPass hk ?_ (ih (by omega))
      intro r hr
      exact hw r ((perm_radixPasses W k rs).mem_iff.mp hr)

/-! ### 4. The bit-string function -/

/-- **The radix sorter, as a function on bit strings**: deserialize into `W`-bit records, run `W`
LSD passes, reserialize.  This is the function `radixTM` computes. -/
def radixSortList (W : ℕ) (bits : List Bool) : List Bool :=
  (radixPasses W W (chunkRecords W bits)).flatten

theorem chunkRecords_radixSortList {W : ℕ} (hW : 0 < W) (bits : List Bool) :
    chunkRecords W (radixSortList W bits) = radixPasses W W (chunkRecords W bits) :=
  chunkRecords_flatten hW _
    (length_of_mem_of_perm (perm_radixPasses W W (chunkRecords W bits))
      (length_of_mem_chunkRecords W bits hW))

/-- **The records of the output are a permutation of the records of the input.** -/
theorem perm_radixSortList {W : ℕ} (hW : 0 < W) (bits : List Bool) :
    (chunkRecords W (radixSortList W bits)).Perm (chunkRecords W bits) := by
  rw [chunkRecords_radixSortList hW]
  exact perm_radixPasses W W _

/-- **The records of the output are sorted by their big-endian value.** -/
theorem pairwise_radixSortList {W : ℕ} (hW : 0 < W) (bits : List Bool) :
    (chunkRecords W (radixSortList W bits)).Pairwise
      fun a b => recordVal a ≤ recordVal b := by
  rw [chunkRecords_radixSortList hW]
  have h := pairwise_lowKey_radixPasses W (length_of_mem_chunkRecords W bits hW) W le_rfl
  simpa using h

/-- **The records of the output are sorted by their `k`-bit key prefix**, for every `k`: the form
a caller with a key field in the high-order bits wants. -/
theorem pairwise_key_radixSortList {W : ℕ} (hW : 0 < W) (k : ℕ) (bits : List Bool) :
    (chunkRecords W (radixSortList W bits)).Pairwise
      fun a b => recordVal (a.take k) ≤ recordVal (b.take k) := by
  have hwidth : ∀ r ∈ chunkRecords W (radixSortList W bits), r.length = W :=
    length_of_mem_of_perm (perm_radixSortList hW bits) (length_of_mem_chunkRecords W bits hW)
  refine List.Pairwise.imp_of_mem ?_ (pairwise_radixSortList hW bits)
  intro a b ha hb hab
  exact recordVal_take_le_of_le ((hwidth a ha).trans (hwidth b hb).symm) hab k

end
end PCP.BGHSV05
