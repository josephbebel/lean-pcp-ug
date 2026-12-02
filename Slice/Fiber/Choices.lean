import Slice.Basic

/-!
# Fiber choices

For a fiber base `F : Slice n (m - 1)`, `fiberChoices F` is the set of coordinates that extend
`F` to an `m`-subset, i.e. the complement of `F`; it has `n - m + 1` elements.
-/

namespace Slice


variable [DecidableEq (Fin n)]

/-- The coordinates that extend a fiber base `F` to an `m`-subset `F ∪ {x}`: the complement of
`F` in `Fin n`. -/
def fiberChoices (F : Slice n (m - 1)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun x => x ∉ (F : Finset (Fin n))

@[simp] lemma mem_fiberChoices {F : Slice n (m - 1)} {x : Fin n} :
    x ∈ fiberChoices F ↔ x ∉ (F : Finset _) := by
  classical
  simp [fiberChoices]

/-- The number of fiber choices equals `n - (m - 1) = n - m + 1`.

This is the fiber size `N` appearing in the energy formulas. -/
lemma card_fiberChoices (F : Slice n (m - 1)) :
    (fiberChoices F).card = Fintype.card (Fin n) - (m - 1) := by
  classical
  unfold fiberChoices

  have h_card_F : (F : Finset (Fin n)).card = m - 1 := F.property

  -- The complement of `F` is the filter defining `fiberChoices F`.
  have h_compl_eq : (F : Finset (Fin n))ᶜ =
      (Finset.univ : Finset (Fin n)).filter fun x => x ∉ (F : Finset (Fin n)) := by
    ext x
    simp [Finset.mem_compl, Finset.mem_filter]

  have h_compl_card := Finset.card_add_card_compl (F : Finset (Fin n))

  rw [← h_compl_eq]

  simp only [Fintype.card_fin] at h_compl_card ⊢
  omega

/-- An element of `fiberChoices F` does not lie in `F`. -/
theorem fiberChoices_witness (F : Slice n (m - 1)) (x : {x // x ∈ fiberChoices F}) :
    x.1 ∉ F.1 :=
  (mem_fiberChoices (F:=F) (x:=x.1)).1 x.2

/-- An element of `fiberChoices F` does not lie in `F` (unattached form). -/
theorem fiberChoices_mem_proof (F : Slice n (m - 1)) (x : Fin n) (hx : x ∈ fiberChoices F) :
    x ∉ (F : Finset _) := by
  simp [fiberChoices] at hx
  exact hx
end Slice
