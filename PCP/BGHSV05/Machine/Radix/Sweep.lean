import PCP.BGHSV05.Machine.Radix.Spec

/-!
# The radix sweep in the shape a tape machine runs it

`PCP.BGHSV05.Machine.Radix.Spec` defines what the least-significant-digit (LSD) radix sweep
computes.  This file restates the same computation in the shape of the machine's control flow, as
`PCP.BGHSV05.Machine.MergeSort.NaturalSweep` does for the merge pass.

Two reshapings are needed.

## The pass counter runs down, not up

`radixPasses W k` is indexed by *passes done*, so its `k`-th pass reads bit `W - k`.  A machine
cannot compute `W - k` without arithmetic; what it can do is hold the bit offset itself in unary on
a counter tape and decrement it.  `radixStep` is that loop step ("pass at the offset one below the
counter, then decrement"), and `radixStep_iterate` says `W` of them, started at `W`, are exactly
`radixPasses W W`.  This is the form `Complexity.TM.loopTM_hoareTime` takes: a self-map with the
counter as its variant.

A uniform per-iteration cost suffices: the iteration count is `W`, and every pass costs `O(L)`
where `L` is the record data (each record is walked `O(W)` cells and `n * W = L`), so the total is
`O(L * W)` with no amortization needed.

## The pass itself is a left-to-right sweep with two buckets

`bitPass` is `filter ++ filter`, which is exactly "sweep the source once, appending each record to
the zero tape or to the one tape, then concatenate".  `filter_take_succ` is the per-record step of
that sweep: the machine's invariant after `k` records is that the buckets hold the two filters of
the first `k` records.

## Note on the time bound

The sweep is `Θ(L * W)`, and `W` is supplied on the tape, so it is not `O(L log L)` uniformly:
an input may legitimately set `W = Θ(L)` (two very wide records), and the machine then runs `Θ(L)`
passes of `Θ(L)` each.  A `Complexity.TM.ComputesInTime` bound is a function of the input length
alone and so cannot see `W`; the sorter is therefore stated as a `HoareTime` triple with bound
`c * (L + 1) * (W + 1)`.  In the layered evaluator the width is
`W = 2 * gatherWidth l + 1 = Θ(log l)`, so a layer of `w` gates costs `O(w * log² l)` to sort, and
`Σ_layers w = size ≤ l` gives the evaluator's `O(l log² l)` bound.
-/

namespace PCP.BGHSV05
section

/-! ### 1. The pass loop, with the offset counted down -/

/-- **One iteration of the machine's pass loop**: run the pass at the offset one below the
counter, then decrement the counter; at counter `0` it is the identity.  The counter is the loop's
variant, and reaching `0` is its exit test, so no arithmetic beyond a unary decrement is needed. -/
def radixStep : List (List Bool) × ℕ → List (List Bool) × ℕ
  | (rs, 0) => (rs, 0)
  | (rs, c + 1) => (bitPass c rs, c)

@[simp] theorem radixStep_zero (rs : List (List Bool)) : radixStep (rs, 0) = (rs, 0) := rfl

@[simp] theorem radixStep_succ (rs : List (List Bool)) (c : ℕ) :
    radixStep (rs, c + 1) = (bitPass c rs, c) := rfl

/-- **The loop runs the passes of `radixPasses`, in order.**  After `k` iterations from the
counter value `W`, the records have had `k` passes and the counter reads `W - k`. -/
theorem radixStep_iterate (W : ℕ) (rs : List (List Bool)) :
    ∀ k, k ≤ W → radixStep^[k] (rs, W) = (radixPasses W k rs, W - k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hpos : W - k = (W - (k + 1)) + 1 := by omega
      rw [hpos, radixStep_succ, radixPasses_succ]

/-! ### 2. One pass as a left-to-right sweep -/

/-- **The per-record step of the sweep.**  Extending the processed prefix by one record appends
that record to exactly one of the two buckets: the machine's invariant, in the form an induction on
the record count uses. -/
theorem filter_take_succ (p : List Bool → Bool) (rs : List (List Bool)) {k : ℕ}
    (hk : k < rs.length) :
    (rs.take (k + 1)).filter p
      = (rs.take k).filter p ++ (if p rs[k] then [rs[k]] else []) := by
  rw [List.take_add_one, List.filter_append]
  congr 1
  rw [List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]

/-- The sweep's two buckets, once the whole source has been read, are the two filters. -/
theorem bitPass_eq (i : ℕ) (rs : List (List Bool)) :
    bitPass i rs
      = rs.filter (fun r => !r.getD i false) ++ rs.filter (fun r => r.getD i false) := rfl

/-! ### 3. What the machine computes, end to end -/

/-- `radixSortList` in loop form: chunk, run the loop from the counter `W`, flatten. -/
theorem radixSortList_eq_iterate (W : ℕ) (bits : List Bool) :
    radixSortList W bits = ((radixStep^[W] (chunkRecords W bits, W)).1).flatten := by
  rw [radixStep_iterate W (chunkRecords W bits) W le_rfl]
  rfl

/-- Every intermediate record list is a permutation of the input's, so the machine's tapes never
hold more than the data it started with. -/
theorem perm_radixStep_iterate (W : ℕ) (rs : List (List Bool)) (k : ℕ) (hk : k ≤ W) :
    ((radixStep^[k] (rs, W)).1).Perm rs := by
  rw [radixStep_iterate W rs k hk]
  exact perm_radixPasses W k rs

end
end PCP.BGHSV05
