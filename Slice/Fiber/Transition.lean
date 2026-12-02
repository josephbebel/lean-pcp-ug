import Slice.Basic
import Slice.Walk

/-!
# Fiber of a transition

The fiber base of a slice-walk transition `S → (S \ {a}) ∪ {b}` is the `(m-1)`-set `S \ {a}`.
-/

namespace Slice


/-- The fiber base `S \ {a}`, an `(m-1)`-set, of the slice-walk transition from `S` that
removes `a` and adds `b`. -/
def transitionFiber (S : Slice n m) (a b : Fin n) (hab : (a, b) ∈ transitions S) : Slice n (m - 1) := by
  classical
  have ha : a ∈ S.1 := by
    have := hab
    simp [transitions] at this
    exact this.1
  exact ⟨S.1.erase a, by
    have : S.1.card = m := S.2
    rw [Finset.card_erase_of_mem ha, this]⟩

/-- The fiber base of the transition `(a, b)` from `S` is `S \ {a}`. -/
lemma transitionFiber_eq_erase (S : Slice n m) (a b : Fin n)
    (hab : (a, b) ∈ transitions S) :
    (transitionFiber S a b hab).1 = S.1.erase a := by
  unfold transitionFiber
  simp
end Slice
