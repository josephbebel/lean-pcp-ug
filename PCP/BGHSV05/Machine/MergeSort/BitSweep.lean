import PCP.BGHSV05.Machine.MergeSort.Spec
import PCP.BGHSV05.Machine.MergeSort.NaturalSweep

/-!
# The merge pass as a bit-string sweep

`PCP.BGHSV05.Machine.MergeSort.NaturalSweep` writes one natural merge pass as a
two-runs-at-a-time recursion on *record lists*.  A Turing machine sees *bit strings*, and its
cursor is a bit position.  This file restates that recursion on bit strings.

As a result the machine's loop invariant can be stated entirely in bit-string terms,

```
emitted ++ tapeSortPass w remaining = tapeSortPass w original,
```

with `remaining` the suffix of the source tape from the cursor.  `chunkRecords_drop` says a
record-aligned cursor is exactly a `drop` on the bit string, and
`natPass_flatten_eq_tapeSortPass` says the tail of the pass on the remaining records *is* the
pass on the remaining bits.  The last section shows that `normalizeBits` right-pads its input with
`false`s to a multiple of the record width (`normalizeBits_eq_append`).
-/

namespace PCP.BGHSV05
section

/-! ### A record-aligned cursor is a `drop` -/

/-- Dropping `k` records is dropping `k * w` bits. -/
theorem chunkRecords_drop {w : ℕ} (hw : 0 < w) :
    ∀ (k : ℕ) (bits : List Bool),
      (chunkRecords w bits).drop k = chunkRecords w (bits.drop (k * w)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro bits
      by_cases hb : bits = []
      · subst hb; simp
      · rw [chunkRecords_eq_cons hw hb, List.drop_succ_cons, ih, List.drop_drop]
        have hkw : w + k * w = (k + 1) * w := by rw [Nat.succ_mul]; omega
        rw [hkw]

/-! ### The pass on the remaining records is the pass on the remaining bits -/

/-- On a list of `w`-wide records, one pass followed by serialization is the bit-level pass. -/
theorem natPass_flatten_eq_tapeSortPass {w : ℕ} (hw : 0 < w) (rs : List (List Bool))
    (h : ∀ r ∈ rs, r.length = w) :
    (natPass recordLe rs).flatten = tapeSortPass w rs.flatten := by
  rw [tapeSortPass, chunkRecords_flatten hw rs h]

/-! ### The sweep, in bits -/

/-- **One step of the bit-level sweep.**  The next two runs are merged and emitted, and the pass
continues on the bits that follow them. -/
theorem tapeSortPass_sweep_pair {w : ℕ} (hw : 0 < w) (bits : List Bool)
    (a : List Bool) (l : List (List Bool)) (b : List Bool) (l₂ : List (List Bool))
    (hrs : chunkRecords w bits = a :: l)
    (h : (splitRun recordLe a l).2 = b :: l₂) :
    tapeSortPass w bits =
      (List.merge (a :: (splitRun recordLe a l).1)
          (b :: (splitRun recordLe b l₂).1) recordLe).flatten
        ++ tapeSortPass w (splitRun recordLe b l₂).2.flatten := by
  have hwide : ∀ r ∈ chunkRecords w bits, r.length = w :=
    length_of_mem_chunkRecords w bits hw
  have hrem : ∀ r ∈ (splitRun recordLe b l₂).2, r.length = w := by
    intro r hr
    refine hwide r ?_
    rw [hrs]
    have h2 : (splitRun recordLe b l₂).1 ++ (splitRun recordLe b l₂).2 = l₂ :=
      splitRun_append recordLe b l₂
    have h1 : (splitRun recordLe a l).1 ++ (splitRun recordLe a l).2 = l :=
      splitRun_append recordLe a l
    have hl₂ : r ∈ l₂ := by rw [← h2]; exact List.mem_append_right _ hr
    have hl : r ∈ l := by
      rw [← h1, h]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hl₂)
    exact List.mem_cons_of_mem _ hl
  rw [tapeSortPass, hrs, natPass_cons_pair recordLe a l b l₂ h, List.flatten_append,
    natPass_flatten_eq_tapeSortPass hw _ hrem]

/-- **The last step of the bit-level sweep.**  A single remaining run is emitted unchanged. -/
theorem tapeSortPass_sweep_single {w : ℕ} (bits : List Bool)
    (a : List Bool) (l : List (List Bool))
    (hrs : chunkRecords w bits = a :: l)
    (h : (splitRun recordLe a l).2 = []) :
    tapeSortPass w bits = (a :: (splitRun recordLe a l).1).flatten := by
  rw [tapeSortPass, hrs, natPass_cons_single recordLe a l h]

/-- The empty case: no records, no output. -/
theorem tapeSortPass_sweep_nil {w : ℕ} (bits : List Bool) (hrs : chunkRecords w bits = []) :
    tapeSortPass w bits = [] := by
  rw [tapeSortPass, hrs, natPass_nil]
  simp

/-! ### Normalization is right-padding

The sweep needs the source tape to hold whole records, so the machine must right-pad its input
to a multiple of `w` before it starts.  `normalizeBits` is exactly that padding. -/

/-- For `1 ≤ m ≤ w`, the number of bits padding `m` up to a multiple of `w` is `w - m`. -/
theorem pad_count_eq {w m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ w) : (w - m % w) % w = w - m := by
  rcases Nat.lt_or_ge m w with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
  · have hm : m = w := by omega
    subst hm
    simp

/-- For `w ≤ m`, removing one record of width `w` does not change `m % w`. -/
theorem sub_mod_self {w m : ℕ} (h : w ≤ m) : (m - w) % w = m % w := by
  conv_rhs => rw [show m = (m - w) + w by omega]
  rw [Nat.add_mod_right]

private theorem normalizeBits_eq_append_aux {w : ℕ} (hw : 0 < w) :
    ∀ (m : ℕ) (x : List Bool), x.length ≤ m →
      normalizeBits w x = x ++ List.replicate ((w - x.length % w) % w) false := by
  intro m
  induction m with
  | zero =>
      intro x hx
      have hxe : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxe
      simp [normalizeBits, Nat.mod_self]
  | succ m ih =>
      intro x hx
      by_cases hxe : x = []
      · subst hxe; simp [normalizeBits, Nat.mod_self]
      · have hxpos : 1 ≤ x.length := by
          rcases x with _ | ⟨b, bs⟩
          · exact absurd rfl hxe
          · simp
        have hih : normalizeBits w (x.drop w)
            = x.drop w ++ List.replicate ((w - (x.drop w).length % w) % w) false :=
          ih (x.drop w) (by simp only [List.length_drop]; omega)
        rw [normalizeBits, chunkRecords_eq_cons hw hxe, List.flatten_cons,
          show (chunkRecords w (x.drop w)).flatten = normalizeBits w (x.drop w) from rfl, hih]
        by_cases hle : x.length ≤ w
        · have hd : x.drop w = [] := List.drop_eq_nil_of_le hle
          have ht : x.take w = x := List.take_of_length_le hle
          rw [hd, ht, padTo, pad_count_eq hxpos hle]
          simp [Nat.mod_self]
        · have hge : w ≤ x.length := by omega
          have htl : (x.take w).length = w := by
            simp only [List.length_take]; omega
          rw [padTo_eq_self htl, ← List.append_assoc, List.take_append_drop]
          congr 2
          simp only [List.length_drop]
          rw [sub_mod_self hge]

/-- **Normalization is right-padding.**  The source tape the sweep needs is the input followed by
just enough `false`s to complete the final record. -/
theorem normalizeBits_eq_append {w : ℕ} (hw : 0 < w) (x : List Bool) :
    normalizeBits w x = x ++ List.replicate ((w - x.length % w) % w) false :=
  normalizeBits_eq_append_aux hw x.length x le_rfl

end
end PCP.BGHSV05
