import Mathlib.Data.Finset.Sort

/-!
# Top sets

Prefix counts, the ballot condition, the componentwise order `ComponentwiseLT` on finsets of
equal size, and top sets: subsets `B ⊆ Fin n` all of whose prefixes contain at most half their
elements from `B`. Top sets index the Young basis of the slice.
-/

open Finset

noncomputable section

namespace Slice


/-- Prefix count: number of elements of `B` strictly below `k`. -/
def prefixCount {n : ℕ} (B : Finset (Fin n)) (k : ℕ) : ℕ :=
  (B.filter fun i => i.val < k).card

/-- Ballot condition for `B`: all prefixes have at most half of their elements in `B`. -/
def ballotCondition {n : ℕ} (B : Finset (Fin n)) : Prop :=
  ∀ k, k ≤ n → 2 * prefixCount B k ≤ k

/-- Whether the `i`-th smallest element of `A` is less than the `i`-th smallest element of `B`
(the sorted lists have the same length since `A.card = B.card`). -/
def sortedEltLT {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card) (i : Fin A.card) : Bool :=
  (A.sort (· ≤ ·)).get ⟨i.val, by simp [Finset.length_sort]⟩ <
  (B.sort (· ≤ ·)).get ⟨i.val, by simp [Finset.length_sort]; omega⟩

/-- `A < B` componentwise: `A` and `B` are disjoint finsets of the same size and, when both are
sorted, each element of `A` is less than the corresponding element of `B`. -/
def ComponentwiseLT {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  ∃ hcard : A.card = B.card, Disjoint A B ∧ ∀ i : Fin A.card, sortedEltLT A B hcard i = true

/-- Decidability of `ComponentwiseLT`. -/
instance {n : ℕ} (A B : Finset (Fin n)) : Decidable (ComponentwiseLT A B) :=
  if h1 : A.card = B.card then
    if h2 : Disjoint A B then
      if h3 : ∀ i : Fin A.card, sortedEltLT A B h1 i = true
      then isTrue ⟨h1, h2, h3⟩
      else isFalse (fun ⟨hcard, _, h⟩ => by
        simp only [sortedEltLT] at h3 h
        have : h1 = hcard := rfl
        exact h3 (by convert h))
    else isFalse (fun ⟨_, h, _⟩ => h2 h)
  else isFalse (fun ⟨h, _, _⟩ => h1 h)

/-- `B` is a top set if it satisfies the ballot condition. -/
def IsTopSet (n : ℕ) (B : Finset (Fin n)) : Prop :=
  ballotCondition (n := n) B

/-- A top set of size `d` in `Fin n`: a `d`-element finset satisfying the ballot condition. -/
structure TopSet (n d : ℕ) where
  val : Finset (Fin n)
  card_eq : val.card = d
  isTop : IsTopSet n val

instance {n d : ℕ} : CoeOut (TopSet n d) (Finset (Fin n)) := ⟨TopSet.val⟩

end Slice
