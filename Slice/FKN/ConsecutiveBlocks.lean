import Slice.FKN.Orbit
import Mathlib.Algebra.BigOperators.Fin

/-!
# A multislice word with consecutive color blocks

Construct the reference word whose colors occur in consecutive blocks,
in decreasing order of multiplicity. Its stabilizer consists exactly of
the permutations preserving the position's block.
-/

namespace Slice.FKN

open scoped BigOperators

variable {n c : ℕ}

theorem sortedWeight_parts_sort_eq (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n)
    (hpos : ∀ i, 0 < κ i) :
    (sortedWeight κ hsum hpos).parts.sort (· ≥ ·) = List.ofFn (κ ∘ weightSort κ) := by
  apply List.Perm.eq_of_sortedGE
  · exact (Multiset.pairwise_sort _ _).sortedGE
  · exact (weightSort_antitone κ).sortedGE_ofFn
  · apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq, weightSort_multiset]
    rfl

/-- Enumerate the positions by block number and position within the block. -/
def sortedBlockPositions (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n) :
    (Σ r : Fin c, Fin (κ (weightSort κ r))) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr
    ((Fintype.sum_equiv (weightSort κ) (fun r => κ (weightSort κ r)) κ (fun _ => rfl)).trans hsum))

theorem sortedBlockPositions_val (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n)
    (r : Fin c) (j : Fin (κ (weightSort κ r))) :
    (sortedBlockPositions κ hsum ⟨r, j⟩ : ℕ) =
      (∑ i : Fin r, κ (weightSort κ (Fin.castLE r.isLt.le i))) + j := by
  simp [sortedBlockPositions]

/-- The block number of a position in the reference word. -/
def sortedRow (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n) (j : Fin n) : Fin c :=
  ((sortedBlockPositions κ hsum).symm j).1

/-- The color of a position in the reference word. -/
def sortedColor (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n) (j : Fin n) : Fin c :=
  weightSort κ (sortedRow κ hsum j)

@[simp]
theorem sortedColor_sortedBlockPositions (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n)
    (r : Fin c) (j : Fin (κ (weightSort κ r))) :
    sortedColor κ hsum (sortedBlockPositions κ hsum ⟨r, j⟩) = weightSort κ r := by
  simp [sortedColor, sortedRow]

/-- Within a sorted block, its positions are indexed by the given color
multiplicity. -/
noncomputable def sortedBlockColorEquiv (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n) (r : Fin c) :
    Fin (κ (weightSort κ r)) ≃ {j : Fin n // sortedColor κ hsum j = weightSort κ r} := by
  let e := sortedBlockPositions κ hsum
  refine Equiv.ofBijective (fun j => ⟨e ⟨r, j⟩, sortedColor_sortedBlockPositions κ hsum r j⟩)
    ⟨?_, ?_⟩
  · intro j k h
    have he := e.injective (congrArg Subtype.val h)
    cases he
    rfl
  · intro j
    obtain ⟨s, k, hk⟩ : ∃ (s : Fin c) (k : Fin (κ (weightSort κ s))),
        e ⟨s, k⟩ = j.val := by
      exact ⟨(e.symm j.val).1, (e.symm j.val).2, e.apply_symm_apply j.val⟩
    have hs : s = r := by
      apply (weightSort κ).injective
      rw [← sortedColor_sortedBlockPositions κ hsum s k]
      exact (congrArg (sortedColor κ hsum) hk).trans j.property
    subst s
    exact ⟨k, Subtype.ext hk⟩

theorem sortedColor_fiber (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n) (i : Fin c) :
    (Finset.univ.filter (fun j : Fin n => sortedColor κ hsum j = i)).card = κ i := by
  let r := (weightSort κ).symm i
  have h := (Fintype.card_congr (sortedBlockColorEquiv κ hsum r).symm).trans (Fintype.card_fin _)
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun j => sortedColor κ hsum j = weightSort κ r))
    (fun _ => by simp)] at h
  simpa [r] using h

/-- A word with the prescribed multiplicities and consecutive color blocks. -/
def sortedMultislice (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n) : Multislice n c κ :=
  ⟨sortedColor κ hsum, sortedColor_fiber κ hsum⟩

attribute [local instance] multisliceMulAction

theorem stabilizer_sortedMultislice (κ : Fin c → ℕ) (hsum : ∑ i, κ i = n) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) (sortedMultislice κ hsum) =
      Equiv.Perm.fiberPreservingSubgroup (sortedRow κ hsum) := by
  rw [multislice_stabilizer_eq_fiberPreservingSubgroup]
  ext g
  simp [sortedMultislice, sortedColor]

end Slice.FKN
