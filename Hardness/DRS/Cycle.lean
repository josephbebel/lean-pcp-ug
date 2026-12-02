import Mathlib

/-!
# Stable sets on a cycle, and Claim 2.1 of [DRS05]

Irit Dinur, Oded Regev and Clifford Smyth, *The Hardness of 3-Uniform Hypergraph Coloring*,
Combinatorica **25**(5):519–535, 2005.  This file formalises the first paragraph of its §2 together
with

> **Claim 2.1.** `C(n,s)_stab ≤ C(n, n - 2s)`.

Following the paper, the cyclic order on `[n]` is the one induced by a permutation `π`; here we
fix the cycle once and for all as `ZMod k` (with `i ↦ i + 1` as the cyclic successor) and let the
permutation enter later, in `Hardness.DRS.Kneser`, as an *embedding* `ZMod k ↪ R` of the
cycle into the ambient vertex set.  A `π`-stable set in the sense of the paper is then exactly the
image under such an embedding of a stable subset of `ZMod k`.

Claim 2.1 needs `2 * r < k` (the paper's `n > 2s`): at `k = 2 * r` it is false, since the
`2 * r`-cycle has two stable `r`-subsets (the even and the odd positions) while
`C(2r, 0) = 1`.  Every use of the claim in §2 has `k = 2r + c - 1` with `c ≥ 2`, so the
hypothesis always holds there.
-/

namespace Hardness.DRS

open Finset

variable {k : ℕ}

/-- `S` is **stable** for the cyclic order on `ZMod k` if it contains no two cyclically adjacent
elements: whenever `i ∈ S` we have `i + 1 ∉ S`.  This is the paper's `π`-stability for the
cyclic order `π`, including its wrap-around clause, since `+1` wraps in `ZMod k`. -/
def IsStable (S : Finset (ZMod k)) : Prop := ∀ i : ZMod k, i ∈ S → i + 1 ∉ S

instance decidableIsStable [NeZero k] (S : Finset (ZMod k)) : Decidable (IsStable S) :=
  inferInstanceAs (Decidable (∀ i : ZMod k, i ∈ S → i + 1 ∉ S))

/-- The vertex set of the Schrijver graph `SG(k, r, id)`: the stable `r`-subsets of the
`k`-cycle.  Its cardinality is the paper's `C(k,r)_stab`. -/
def stableSubsets (k r : ℕ) [NeZero k] : Finset (Finset (ZMod k)) :=
  (Finset.powersetCard r (Finset.univ : Finset (ZMod k))).filter IsStable

variable [NeZero k]

@[simp] theorem mem_stableSubsets {r : ℕ} {S : Finset (ZMod k)} :
    S ∈ stableSubsets k r ↔ S.card = r ∧ IsStable S := by
  simp [stableSubsets, Finset.mem_powersetCard]

theorem card_eq_of_mem_stableSubsets {r : ℕ} {S : Finset (ZMod k)}
    (hS : S ∈ stableSubsets k r) : S.card = r := (mem_stableSubsets.1 hS).1

/-! ### The gap set of a stable set -/

/-- `S + 1`, the cyclic shift of `S`. -/
def succSet (S : Finset (ZMod k)) : Finset (ZMod k) := S.image (· + 1)

omit [NeZero k] in
@[simp] theorem mem_succSet {S : Finset (ZMod k)} {i : ZMod k} :
    i ∈ succSet S ↔ i - 1 ∈ S := by
  simp only [succSet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; simpa using hj
  · intro h; exact ⟨i - 1, h, by ring⟩

omit [NeZero k] in
theorem card_succSet (S : Finset (ZMod k)) : (succSet S).card = S.card :=
  Finset.card_image_of_injective _ (add_left_injective 1)

/-- `S ∪ (S + 1)`, the complement of the paper's set of gaps. -/
def coshadow (S : Finset (ZMod k)) : Finset (ZMod k) := S ∪ succSet S

omit [NeZero k] in
@[simp] theorem mem_coshadow {S : Finset (ZMod k)} {i : ZMod k} :
    i ∈ coshadow S ↔ i ∈ S ∨ i - 1 ∈ S := by
  simp [coshadow]

omit [NeZero k] in
theorem subset_coshadow (S : Finset (ZMod k)) : S ⊆ coshadow S := fun _ h => by
  simp [mem_coshadow, h]

/-- The paper's `{i : i ∉ S and i - 1 ∉ S}`, the set of *gaps* of `S`. -/
def gap (S : Finset (ZMod k)) : Finset (ZMod k) := (coshadow S)ᶜ

@[simp] theorem mem_gap {S : Finset (ZMod k)} {i : ZMod k} :
    i ∈ gap S ↔ i ∉ S ∧ i - 1 ∉ S := by
  simp [gap, mem_coshadow, not_or]

omit [NeZero k] in
/-- For a stable set the two halves `S` and `S + 1` of the coshadow are disjoint. -/
theorem disjoint_succSet {S : Finset (ZMod k)} (hS : IsStable S) : Disjoint S (succSet S) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_succSet] at hi'
  exact hS _ hi' (by simpa using hi)

omit [NeZero k] in
theorem card_coshadow {S : Finset (ZMod k)} (hS : IsStable S) :
    (coshadow S).card = 2 * S.card := by
  rw [coshadow, Finset.card_union_of_disjoint (disjoint_succSet hS), card_succSet]
  ring

theorem card_gap {r : ℕ} {S : Finset (ZMod k)} (hS : IsStable S) (hcard : S.card = r) :
    (gap S).card = k - 2 * r := by
  rw [gap, Finset.card_compl, card_coshadow hS, hcard, ZMod.card]

/-! ### `S` is determined by its coshadow -/

omit [NeZero k] in
/-- The key step: on the coshadow of a stable set, membership in `S` alternates. -/
theorem mem_iff_sub_one_not_mem {S : Finset (ZMod k)} (hS : IsStable S) {i : ZMod k}
    (hi : i ∈ coshadow S) : i ∈ S ↔ i - 1 ∉ S := by
  rw [mem_coshadow] at hi
  constructor
  · intro h h'
    exact hS _ h' (by simpa using h)
  · intro h
    exact hi.resolve_right h

omit [NeZero k] in
/-- Walking backwards from a gap, membership in a stable set is forced by its coshadow. -/
theorem mem_iff_mem_of_coshadow_eq {S S' : Finset (ZMod k)} (hS : IsStable S) (hS' : IsStable S')
    (h : coshadow S = coshadow S') :
    ∀ (j : ℕ) (i : ZMod k), i - (j : ZMod k) ∉ coshadow S → (i ∈ S ↔ i ∈ S') := by
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [Nat.cast_zero, sub_zero] at hi
    have h1 : i ∉ S := fun hmem => hi (subset_coshadow S hmem)
    have h2 : i ∉ S' := fun hmem => hi (h ▸ subset_coshadow S' hmem)
    simp [h1, h2]
  | succ j ih =>
    intro i hi
    have hstep : i - ((j + 1 : ℕ) : ZMod k) = (i - 1) - (j : ZMod k) := by push_cast; ring
    rw [hstep] at hi
    by_cases hmem : i ∈ coshadow S
    · have hprev := ih (i - 1) hi
      rw [mem_iff_sub_one_not_mem hS hmem, mem_iff_sub_one_not_mem hS' (h ▸ hmem), hprev]
    · have h1 : i ∉ S := fun hm => hmem (subset_coshadow S hm)
      have h2 : i ∉ S' := fun hm => hmem (h ▸ subset_coshadow S' hm)
      simp [h1, h2]

/-- A stable set with at least one gap is determined by its coshadow, hence by its gap set. -/
theorem eq_of_coshadow_eq {S S' : Finset (ZMod k)} (hS : IsStable S) (hS' : IsStable S')
    (hgap : (gap S).Nonempty) (h : coshadow S = coshadow S') : S = S' := by
  obtain ⟨z, hz⟩ := hgap
  rw [gap, Finset.mem_compl] at hz
  ext i
  refine mem_iff_mem_of_coshadow_eq hS hS' h ((i - z).val) i ?_
  have : i - (((i - z).val : ℕ) : ZMod k) = z := by
    rw [ZMod.natCast_rightInverse _]
    ring
  rwa [this]

theorem eq_of_gap_eq {S S' : Finset (ZMod k)} (hS : IsStable S) (hS' : IsStable S')
    (hgap : (gap S).Nonempty) (h : gap S = gap S') : S = S' := by
  refine eq_of_coshadow_eq hS hS' hgap ?_
  have := congrArg (fun t : Finset (ZMod k) => tᶜ) h
  simpa [gap] using this

/-! ### Claim 2.1 -/

/-- **[DRS05, Claim 2.1]**  `C(k,r)_stab ≤ C(k, k - 2r)`: the number of stable `r`-subsets of
the `k`-cycle is at most the number of `(k - 2r)`-subsets, because a stable set is determined by
its gap set, which has exactly `k - 2r` elements.

The hypothesis `2 * r < k` is needed: at `k = 2 * r` the `k`-cycle has two stable `r`-subsets
but `C(k, 0) = 1`. -/
theorem claim2_1 {r : ℕ} (hr : 2 * r < k) :
    (stableSubsets k r).card ≤ Nat.choose k (k - 2 * r) := by
  classical
  have hcard : (Finset.powersetCard (k - 2 * r) (Finset.univ : Finset (ZMod k))).card
      = Nat.choose k (k - 2 * r) := by
    rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn gap ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, mem_stableSubsets] at hS
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, card_gap hS.2 hS.1⟩
  · intro S hS S' hS' hEq
    simp only [Finset.mem_coe, mem_stableSubsets] at hS hS'
    refine eq_of_gap_eq hS.2 hS'.2 ?_ hEq
    rw [← Finset.card_pos, card_gap hS.2 hS.1]
    omega

end Hardness.DRS
