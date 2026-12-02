import ForMathlib.Combinatorics.Young.HookKostka
import Slice.FKN.FrobeniusEigenvalue

/-!
# Hook tableaux for the second multislice partition

The shape of the second partition is `(n - 1, 1)`. Its hook-length product
is `n * (n - 2)!`, and its Kostka number for positive multiplicities of
`c` colors is `c - 1`.
-/

namespace Slice.FKN

open scoped BigOperators
open YoungDiagram SemistandardYoungTableau

/-- The Young diagram of the second partition of `n`. -/
def secondPartitionDiagram (n : ℕ) (hn : 2 ≤ n) : YoungDiagram :=
  ofRowLens ((secondPartition n hn).parts.sort (· ≥ ·))
    ((Multiset.pairwise_sort _ _).sortedGE)

theorem secondPartitionDiagram_eq_hookShape (n : ℕ) (hn : 2 ≤ n) :
    secondPartitionDiagram n hn = hookShape (n - 2) 1 := by
  have hrows : (secondPartition n hn).parts.sort (· ≥ ·) =
      (n - 2 + 1) :: List.replicate 1 1 := by
    rw [sort_secondPartition, show n - 2 + 1 = n - 1 by omega]
    rfl
  unfold secondPartitionDiagram hookShape
  congr

theorem secondPartitionDiagram_hookLengthProduct (n : ℕ) (hn : 2 ≤ n) :
    (secondPartitionDiagram n hn).cellHookLengthProduct = n * (n - 2).factorial := by
  rw [secondPartitionDiagram_eq_hookShape, cellHookLengthProduct_hookShape,
    show n - 2 + 1 + 1 = n by omega, Nat.factorial_one, Nat.mul_one]

/-- The tableau content with `κ i` copies of the label `i`. -/
def multisliceContent {c : ℕ} (κ : Fin c → ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin c)).val.bind (fun i => Multiset.replicate (κ i) i.val)

@[simp]
theorem card_multisliceContent {c : ℕ} (κ : Fin c → ℕ) :
    (multisliceContent κ).card = ∑ i : Fin c, κ i := by
  simp [multisliceContent, Multiset.card_bind, Fin.sum_ofFn]

theorem mem_multisliceContent {c : ℕ} {κ : Fin c → ℕ} (hpos : ∀ i, 0 < κ i) {a : ℕ} :
    a ∈ multisliceContent κ ↔ a < c := by
  simp only [multisliceContent, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
    true_and, Multiset.mem_replicate]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact i.isLt
  · intro ha
    exact ⟨⟨a, ha⟩, (hpos _).ne', rfl⟩

theorem toFinset_multisliceContent {c : ℕ} {κ : Fin c → ℕ} (hpos : ∀ i, 0 < κ i) :
    (multisliceContent κ).toFinset = Finset.range c := by
  ext
  rw [Multiset.mem_toFinset, Finset.mem_range, mem_multisliceContent hpos]

/-- The second-partition Kostka number of a multislice with positive color
counts is the number of colors other than the least color. -/
theorem card_withContent_secondPartitionDiagram {n c : ℕ} (hn : 2 ≤ n) (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) :
    Nat.card (WithContent (secondPartitionDiagram n hn) (multisliceContent κ)) = c - 1 := by
  have hc : 0 < c := by
    by_contra! h
    obtain rfl : c = 0 := by omega
    simp at hsum
    omega
  rw [secondPartitionDiagram_eq_hookShape, card_withContent_hookShape_leg_one
    (m := 0) ((mem_multisliceContent hpos).2 hc) (fun a _ => Nat.zero_le a)
    (by rw [card_multisliceContent, hsum]; omega), toFinset_multisliceContent hpos,
    Finset.card_range]

end Slice.FKN
