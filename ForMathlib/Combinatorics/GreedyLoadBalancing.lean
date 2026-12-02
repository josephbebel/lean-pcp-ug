import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# Greedy load balancing

Nonnegative items of weight at most `m` can be split into `k` bins so that every bin receives at
least `(total)/k − m` (`exists_balanced_partition`). This is list scheduling: process the items in
any order, always adding the next one to a currently lightest bin.

The proof (`exists_balanced_assignment`) keeps the invariant `maxⱼ wⱼ ≤ minⱼ wⱼ + m` along a
`Finset` induction. Adding an item of weight `≤ m` to a lightest bin preserves it: the updated bin
ends at most `min + m`, which bounds the new maximum, while the new minimum is still at least the
old one. At the end, `total = ∑ⱼ wⱼ ≤ k·(wⱼ + m)` for every `j`, which is the claim.

The result supplies the partition into blocks of comparable variance needed to turn
`Boolean.Cube.rademacher_lower_tail_blocks` into a lower tail bound, in the module
`Probability.Tails.Rademacher`.
-/

namespace ForMathlib

variable {ι : Type*} {k : ℕ}

/-- The total weight of the items of `s` that `part` assigns to bin `j`. -/
def blockLoad (c : ι → ℝ) (part : ι → Fin k) (s : Finset ι) (j : Fin k) : ℝ :=
  ∑ i ∈ s.filter (fun i => part i = j), c i

@[simp] lemma blockLoad_empty (c : ι → ℝ) (part : ι → Fin k) (j : Fin k) :
    blockLoad c part ∅ j = 0 := by simp [blockLoad]

lemma blockLoad_nonneg {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (part : ι → Fin k) (s : Finset ι)
    (j : Fin k) : 0 ≤ blockLoad c part s j :=
  Finset.sum_nonneg fun i _ => hc i

/-- Adding one item to bin `j₀` increases exactly that bin's load. -/
lemma blockLoad_insert [DecidableEq ι] (c : ι → ℝ) {a : ι} {s : Finset ι} (ha : a ∉ s)
    (part : ι → Fin k) (j j₀ : Fin k) :
    blockLoad c (Function.update part a j₀) (insert a s) j
      = blockLoad c part s j + (if j₀ = j then c a else 0) := by
  classical
  have hs : s.filter (fun i => Function.update part a j₀ i = j)
      = s.filter (fun i => part i = j) := by
    refine Finset.filter_congr fun i hi => ?_
    have hia : i ≠ a := fun hc => ha (hc ▸ hi)
    rw [Function.update_of_ne hia]
  by_cases h : j₀ = j
  · subst h
    have h1 : (insert a s).filter (fun i => Function.update part a j₀ i = j₀)
        = insert a (s.filter (fun i => part i = j₀)) := by
      rw [Finset.filter_insert, Function.update_self]
      simp [hs]
    rw [blockLoad, h1, Finset.sum_insert (fun hc => ha (Finset.mem_filter.mp hc).1), blockLoad]
    split_ifs with hh
    · ring
    · exact absurd rfl hh
  · have h1 : (insert a s).filter (fun i => Function.update part a j₀ i = j)
        = s.filter (fun i => part i = j) := by
      rw [Finset.filter_insert, Function.update_self]
      simp [h, hs]
    rw [blockLoad, h1, blockLoad]
    split_ifs
    ring

/-- For nonnegative weights `c i ≤ m` (with `0 ≤ m`) and any finite set `s` of items, there is an
assignment `part` of the items to `k ≥ 1` bins whose loads on `s` differ pairwise by at most `m`.
The assignment is built by greedy list scheduling. -/
theorem exists_balanced_assignment [DecidableEq ι] [NeZero k] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    {m : ℝ} (hm : ∀ i, c i ≤ m) (hm0 : 0 ≤ m) (s : Finset ι) :
    ∃ part : ι → Fin k, ∀ j j' : Fin k,
      blockLoad c part s j ≤ blockLoad c part s j' + m := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hk⟩, fun j j' => by simp [hm0]⟩
  | insert a s ha ih =>
      obtain ⟨part, hpart⟩ := ih
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
        (blockLoad c part s) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      refine ⟨Function.update part a j₀, fun j j' => ?_⟩
      rw [blockLoad_insert c ha part j j₀, blockLoad_insert c ha part j' j₀]
      split_ifs with h1 h2 h3
      · linarith [hpart j j']
      · -- `j` is the bin we just loaded, and `j₀` was lightest
        have hmin := hj₀ j' (Finset.mem_univ j')
        rw [h1] at hmin
        linarith [hm a]
      · linarith [hpart j j', hc a]
      · linarith [hpart j j']

/-- The bin loads sum to the total weight: `∑ⱼ blockLoad c part s j = ∑_{i ∈ s} c i`. -/
lemma sum_blockLoad (c : ι → ℝ) (part : ι → Fin k) (s : Finset ι) :
    ∑ j : Fin k, blockLoad c part s j = ∑ i ∈ s, c i := by
  classical
  simp only [blockLoad, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **Greedy load balancing.** If `0 ≤ c i ≤ m` for every item of a finite type `ι` and `k ≥ 1`,
there is an assignment of the items to `k` bins in which every bin has load at least
`(∑ᵢ c i)/k − m`. -/
theorem exists_balanced_partition [DecidableEq ι] [NeZero k] [Fintype ι] (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) {m : ℝ} (hm : ∀ i, c i ≤ m) (hm0 : 0 ≤ m) :
    ∃ part : ι → Fin k, ∀ j : Fin k,
      (∑ i, c i) / (k : ℝ) - m ≤ blockLoad c part Finset.univ j := by
  classical
  obtain ⟨part, hpart⟩ :=
    exists_balanced_assignment (k := k) c hc hm hm0 (Finset.univ : Finset ι)
  refine ⟨part, fun j => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hle : ∑ j' : Fin k, blockLoad c part Finset.univ j'
      ≤ ∑ _j' : Fin k, (blockLoad c part Finset.univ j + m) :=
    Finset.sum_le_sum fun j' _ => hpart j' j
  rw [sum_blockLoad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [sub_le_iff_le_add, div_le_iff₀ hkpos]
  linarith

end ForMathlib
