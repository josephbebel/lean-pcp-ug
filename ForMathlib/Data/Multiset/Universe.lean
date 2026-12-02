import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

/-! # Multisets indexed by finite types -/

namespace Finset

/-- Reindex a multiset of values along an equivalence, retaining multiplicities. -/
theorem map_val_univ_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → γ) :
    (univ : Finset β).val.map g = (univ : Finset α).val.map (g ∘ e) := by
  conv_lhs => rw [← map_univ_equiv e]
  rw [map_val, Multiset.map_map]
  rfl

/-- Split a multiset of values indexed by a disjoint sum into the two summands. -/
theorem map_val_univ_sum {α β γ : Type*} [Fintype α] [Fintype β]
    (g : α ⊕ β → γ) :
    (univ : Finset (α ⊕ β)).val.map g =
      (univ : Finset α).val.map (g ∘ Sum.inl) + (univ : Finset β).val.map (g ∘ Sum.inr) := by
  rw [← univ_disjSum_univ (α := α) (β := β), val_disjSum, Multiset.map_disjSum]
  rfl

end Finset
