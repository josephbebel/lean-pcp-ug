import Slice.Basic
import Slice.Fiber.Choices
import Slice.Fiber.Member

/-!
# Fiber points

The fiber over a fiber base `F`, as a finset of slices (`fiberPoints`), and its cardinality
`n - m + 1`.
-/

namespace Slice


/-- The fiber over `F`: the set of all `m`-subsets of the form `F ∪ {x}` for `x ∉ F`.

It has as many elements as `fiberChoices F` (`card_fiberPoints`), namely `n - (m - 1)`
(`card_fiberChoices`). -/
def fiberPoints (hm : 0 < m) (F : Slice n (m - 1)) : Finset (Slice n m) := by
  classical
  refine ((fiberChoices F).attach).image ?_
  intro x
  have hx : x.1 ∉ (F : Finset _) := (fiberChoices_witness F x)
  exact fiberMember hm F x.1 hx

lemma card_fiberPoints (hm : 0 < m) (F : Slice n (m - 1)) :
    (fiberPoints hm F).card = (fiberChoices F).card := by
  classical
  unfold fiberPoints
  let f : {x // x ∈ fiberChoices F} → Slice n m := fun x =>
    let hx : x.1 ∉ (F : Finset _) := (fiberChoices_witness F x)
    fiberMember hm F x.1 hx
  have hinj : Function.Injective f := by
    intro x₁ x₂ hEq
    have hx₁ : x₁.1 ∉ (F : Finset _) := by
      have : x₁.1 ∈ fiberChoices F := x₁.property
      exact (mem_fiberChoices (F:=F) (x:=x₁.1)).1 this
    have hx₂ : x₂.1 ∉ (F : Finset _) := by
      have : x₂.1 ∈ fiberChoices F := x₂.property
      exact (mem_fiberChoices (F:=F) (x:=x₂.1)).1 this
    have h₁ : (fiberMember hm F x₁.1 hx₁ : Finset (Fin n)) = insert x₁.1 F.1 := rfl
    have h₂ : (fiberMember hm F x₂.1 hx₂ : Finset (Fin n)) = insert x₂.1 F.1 := rfl
    have hins : insert x₁.1 F.1 = insert x₂.1 F.1 := by
      show (f x₁ : Finset (Fin n)) = (f x₂ : Finset (Fin n))
      simpa [f, h₁, h₂] using congr_arg (fun s : Slice n m => (s : Finset (Fin n))) hEq
    have : x₁.1 = x₂.1 := by
      have : x₁.1 ∈ insert x₂.1 F.1 := by
        rw [← hins]; exact Finset.mem_insert_self x₁.1 F.1
      cases Finset.mem_insert.mp this with
      | inl h => exact h
      | inr h => exact (hx₁ h).elim
    exact Subtype.ext this
  have : ((fiberChoices F).attach).card = (fiberChoices F).card := Finset.card_attach
  rw [← this]
  exact Finset.card_image_of_injective (fiberChoices F).attach hinj
end Slice
