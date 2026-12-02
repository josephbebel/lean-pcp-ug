import Boolean.FiniteGroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Submodules of cardinality `≤ 2` over `F2`

A submodule of an `F2`-vector space with at most two elements is contained in the span of a single
vector (`submodule_le_span_of_card_le_two`).  The corollary `range_le_span_of_card_range_le_two`
turns `Nat.card (LinearMap.range f) ≤ 2` into `LinearMap.range f ≤ Submodule.span F2 {y}`.
-/

namespace UniqueGames
section
open Boolean

noncomputable section

section CardLeTwo

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- In a type with at most two elements, every element is one of two given distinct ones. -/
lemma forall_eq_or_eq_of_card_le_two {a b : α} (hab : a ≠ b) (hcard : Fintype.card α ≤ 2) (x : α) :
    x = a ∨ x = b := by
  classical
  by_contra hx
  have hxa : x ≠ a := by
    intro h
    exact hx (Or.inl h)
  have hxb : x ≠ b := by
    intro h
    exact hx (Or.inr h)
  have hxmem : x ∉ ({a, b} : Finset α) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hxa, hxb]
  let t : Finset α := Finset.cons x ({a, b} : Finset α) hxmem
  have htcard : t.card = 3 := by
    have hpair : ({a, b} : Finset α).card = 2 := by
      simpa using (Finset.card_pair hab)
    -- `x ∉ {a,b}` so cons increases the card by `1`.
    simpa [t, hpair] using (Finset.card_cons (s := ({a, b} : Finset α)) (a := x) hxmem)
  have hle : t.card ≤ Fintype.card α := Finset.card_le_univ t
  have h3le : 3 ≤ Fintype.card α := by
    simpa [htcard] using hle
  have : (3 : ℕ) ≤ 2 := le_trans h3le hcard
  exact (by decide : ¬((3 : ℕ) ≤ 2)) this

end CardLeTwo

section Submodule

variable {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]

/-- A submodule with at most two elements lies in the span of one vector. -/
theorem submodule_le_span_of_card_le_two (S : Submodule F2 V) (hcard : Nat.card (↥S) ≤ 2) :
    ∃ y : V, S ≤ Submodule.span F2 ({y} : Set V) := by
  classical
  by_cases hbot : S = ⊥
  · refine ⟨0, ?_⟩
    -- `⊥ ≤ span {0}`.
    simp [hbot]
  · rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨y, hyS, hy0⟩
    refine ⟨y, ?_⟩
    intro x hx
    -- Work in the finite type `↥S`, where we know `card ≤ 2`.
    have hab : (0 : S) ≠ ⟨y, hyS⟩ := by
      intro h
      have : (0 : V) = y := congrArg Subtype.val h
      exact hy0 (by simpa using this.symm)
    have hcard' : Fintype.card (↥S) ≤ 2 := by
      simpa using hcard
    have hx' :
        (⟨x, hx⟩ : S) = 0 ∨ (⟨x, hx⟩ : S) = ⟨y, hyS⟩ :=
      forall_eq_or_eq_of_card_le_two (α := ↥S) hab hcard' ⟨x, hx⟩
    cases hx' with
    | inl hx0 =>
        have : (x : V) = 0 := congrArg Subtype.val hx0
        simp [this]
    | inr hxy =>
        have : (x : V) = y := congrArg Subtype.val hxy
        have hyspan : y ∈ Submodule.span F2 ({y} : Set V) := by
          exact Submodule.subset_span (by simp)
        simp [this, hyspan]

omit [Fintype V] in
/-- A linear map whose range has at most two elements has range inside the span of one vector. -/
theorem range_le_span_of_card_range_le_two {W : Type*} [AddCommGroup W] [Module F2 W] [Fintype W]
    (f : V →ₗ[F2] W) (hcard : Nat.card (↥(LinearMap.range f)) ≤ 2) :
    ∃ y : W, LinearMap.range f ≤ Submodule.span F2 ({y} : Set W) := by
  classical
  simpa using submodule_le_span_of_card_le_two (V := W) (S := LinearMap.range f) hcard

end Submodule

end

end
end UniqueGames
