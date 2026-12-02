import Slice.LowDegreeTest.Lemma61.Claim64Probability

/-!
# Cardinalities of the Claim 6.5 overlap sets

In the proof of Claim 6.5 of TR26-152 the two edges are put in canonical position on the first
coordinates of `Fin (2 * n)`: the star edges `{0, 1}`, `{0, 2}` and the matching edges `{0, 1}`,
`{2, 3}`. This file defines the overlap sets of the slice `Slice (2 * n) n` on which the endpoints
of both edges take prescribed values, and computes their cardinalities as binomial coefficients.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The coordinate `k < 4` of `Fin (2 * n)`, for `2 ≤ n`; the canonical edge endpoints in
Claim 6.5. -/
def claim65_coord {n : ℕ} (hn : 2 ≤ n) (k : Fin 4) : Fin (2 * n) :=
  ⟨k.val, by omega⟩

/-! ### Canonical overlap fibers from Claim 6.5 -/

/-- The star overlap set for the edges `{0, 1}`, `{0, 2}`: for `b = 0` the slice points containing
`1, 2` and not `0`, for `b = 1` those containing `0` and neither `1` nor `2`. -/
def claim65_starOverlapSet {n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    Finset (Slice (2 * n) n) :=
  if b = 0 then
    (Finset.univ : Finset (Slice (2 * n) n)).filter (fun T =>
      {claim65_coord hn 1, claim65_coord hn 2} ⊆ T.1 ∧
        T.1 ∩ {claim65_coord hn 0} = ∅)
  else
    (Finset.univ : Finset (Slice (2 * n) n)).filter (fun T =>
      {claim65_coord hn 0} ⊆ T.1 ∧
        T.1 ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅)

/-- The matching overlap set for the edges `{0, 1}`, `{2, 3}`: the slice points containing `0`
(if `b = 0`) or `1` (if `b = 1`) and `2` (if `c = 0`) or `3` (if `c = 1`), and avoiding the
other two of these coordinates. -/
def claim65_matchingOverlapSet {n : ℕ} (hn : 2 ≤ n) (b c : Fin 2) :
    Finset (Slice (2 * n) n) :=
  if b = 0 then
    if c = 0 then
      (Finset.univ : Finset (Slice (2 * n) n)).filter (fun T =>
        {claim65_coord hn 0, claim65_coord hn 2} ⊆ T.1 ∧
          T.1 ∩ {claim65_coord hn 1, claim65_coord hn 3} = ∅)
    else
      (Finset.univ : Finset (Slice (2 * n) n)).filter (fun T =>
        {claim65_coord hn 0, claim65_coord hn 3} ⊆ T.1 ∧
          T.1 ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅)
  else if c = 0 then
    (Finset.univ : Finset (Slice (2 * n) n)).filter (fun T =>
      {claim65_coord hn 1, claim65_coord hn 2} ⊆ T.1 ∧
        T.1 ∩ {claim65_coord hn 0, claim65_coord hn 3} = ∅)
  else
    (Finset.univ : Finset (Slice (2 * n) n)).filter (fun T =>
      {claim65_coord hn 1, claim65_coord hn 3} ⊆ T.1 ∧
        T.1 ∩ {claim65_coord hn 0, claim65_coord hn 2} = ∅)

/-- The number of `r`-subsets of `Fin N` containing `pset` and avoiding the disjoint set `qset` is
`(N - |pset| - |qset|).choose (r - |pset|)`. -/
lemma claim65_slice_fixed_membership_card
    {N r : ℕ} (pset qset : Finset (Fin N))
    (hpq : Disjoint pset qset) (hpr : pset.card ≤ r) :
    ((Finset.univ : Finset (Slice N r)).filter
      (fun T => pset ⊆ T.1 ∧ T.1 ∩ qset = ∅)).card =
      (N - pset.card - qset.card).choose (r - pset.card) := by
  classical
  have hfilter := claim64_slice_filter_val_card
    (N := N) (r := r)
    (Q := fun S => pset ⊆ S ∧ S ∩ qset = ∅)
  exact hfilter.trans (claim64_fixed_membership_card pset qset hpq hpr)

lemma claim65_starOverlapSet_card {n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    (claim65_starOverlapSet hn b).card = (2 * n - 3).choose (n - 1) := by
  fin_cases b
  · have hcard := claim65_slice_fixed_membership_card
      ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
      {claim65_coord hn 0} (by
        rw [Finset.disjoint_left]
        simp [claim65_coord]) (by simpa [claim65_coord] using hn)
    have hchoose :
        (2 * n - 2 - 1).choose (n - 2) =
          (2 * n - 3).choose (n - 1) := by
      have hN : 2 * n - 2 - 1 = 2 * n - 3 := by omega
      have hk : (2 * n - 3) - (n - 2) = n - 1 := by omega
      calc
        (2 * n - 2 - 1).choose (n - 2) =
            (2 * n - 3).choose (n - 2) := by
              rw [hN]
        _ = (2 * n - 3).choose ((2 * n - 3) - (n - 2)) := by
          symm
          exact Nat.choose_symm (by omega)
        _ = (2 * n - 3).choose (n - 1) := by
          rw [hk]
    simpa [claim65_starOverlapSet, claim65_coord, hchoose] using hcard
  · have hcard := claim65_slice_fixed_membership_card
      {claim65_coord hn 0} ({claim65_coord hn 1, claim65_coord hn 2} :
        Finset (Fin (2 * n))) (by
        rw [Finset.disjoint_left]
        simp [claim65_coord]) (by
          have hn1 : 1 ≤ n := by omega
          simpa [claim65_coord] using hn1)
    have hN : 2 * n - 1 - 2 = 2 * n - 3 := by omega
    simpa [claim65_starOverlapSet, claim65_coord, hN] using hcard

lemma claim65_matchingOverlapSet_card {n : ℕ} (hn : 2 ≤ n)
    (b c : Fin 2) :
    (claim65_matchingOverlapSet hn b c).card = (2 * n - 4).choose (n - 2) := by
  fin_cases b <;> fin_cases c
  · have hcard := claim65_slice_fixed_membership_card
      ({claim65_coord hn 0, claim65_coord hn 2} : Finset (Fin (2 * n)))
      {claim65_coord hn 1, claim65_coord hn 3} (by
        rw [Finset.disjoint_left]
        simp [claim65_coord]) (by simpa [claim65_coord] using hn)
    have hN : 2 * n - 2 - 2 = 2 * n - 4 := by omega
    simpa [claim65_matchingOverlapSet, claim65_coord, hN] using hcard
  · have hcard := claim65_slice_fixed_membership_card
      ({claim65_coord hn 0, claim65_coord hn 3} : Finset (Fin (2 * n)))
      {claim65_coord hn 1, claim65_coord hn 2} (by
        rw [Finset.disjoint_left]
        simp [claim65_coord]) (by simpa [claim65_coord] using hn)
    have hN : 2 * n - 2 - 2 = 2 * n - 4 := by omega
    simpa [claim65_matchingOverlapSet, claim65_coord, hN] using hcard
  · have hcard := claim65_slice_fixed_membership_card
      ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
      {claim65_coord hn 0, claim65_coord hn 3} (by
        rw [Finset.disjoint_left]
        simp [claim65_coord]) (by simpa [claim65_coord] using hn)
    have hN : 2 * n - 2 - 2 = 2 * n - 4 := by omega
    simpa [claim65_matchingOverlapSet, claim65_coord, hN] using hcard
  · have hcard := claim65_slice_fixed_membership_card
      ({claim65_coord hn 1, claim65_coord hn 3} : Finset (Fin (2 * n)))
      {claim65_coord hn 0, claim65_coord hn 2} (by
        rw [Finset.disjoint_left]
        simp [claim65_coord]) (by simpa [claim65_coord] using hn)
    have hN : 2 * n - 2 - 2 = 2 * n - 4 := by omega
    simpa [claim65_matchingOverlapSet, claim65_coord, hN] using hcard

end

end Slice.LowDegreeTest
