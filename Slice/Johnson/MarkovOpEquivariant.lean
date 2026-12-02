import Slice.MarkovOp
import Slice.PermAction

/-!
# Permutation equivariance of the Johnson Markov operator

The transitions of the Johnson walk, its one-step update and its Markov operator `markovOp` commute
with permutations of the coordinates (`markovOp_equivariant_johnson`). This lets coordinate
permutations pass through `markovOp` and hence through spectral projections defined as
polynomials in `markovOpLinear` (e.g. `degreeProj`).
-/

namespace Slice

open scoped BigOperators

variable {m k : ℕ} [DecidableEq (Fin m)]

/-- Transitions are equivariant: `(a,b)` is a transition from `S` iff `(σ a, σ b)` is a transition
from `σ • S`. -/
lemma transitions_perm_johnson (σ : Equiv.Perm (Fin m)) (S : Slice m k) (a b : Fin m) :
    (a, b) ∈ transitions S ↔ (σ a, σ b) ∈ transitions (permOnSlice σ S) := by
  classical
  simp only [mem_transitions, permOnSlice_mem]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩ <;> simpa using ‹_›
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · have : σ⁻¹ (σ a) = a := by simp
      simpa [this] using ha
    · have : σ⁻¹ (σ b) = b := by simp
      simpa [this] using hb

/-- The one-step update commutes with permutation: `σ • step S a b = step (σ • S) (σ a) (σ b)`. -/
lemma step_perm_johnson (σ : Equiv.Perm (Fin m)) (S : Slice m k) (a b : Fin m)
    (h : (a, b) ∈ transitions S) :
    permOnSlice σ (step S a b h) =
    step (permOnSlice σ S) (σ a) (σ b) ((transitions_perm_johnson (m := m) (k := k) σ S a b).mp h) := by
  classical
  ext i
  have ha := (mem_transitions.mp h).1
  have hb := (mem_transitions.mp h).2
  simp only [permOnSlice_mem, step, Slice.swap, Subtype.coe_mk, Finset.mem_insert, Finset.mem_erase,
    ne_eq]
  constructor
  · -- Forward direction
    intro hmem
    obtain (h_eq | ⟨h_ne, h_in⟩) := hmem
    · -- σ⁻¹ i = b
      left
      calc i = σ (σ⁻¹ i) := by simp
      _ = σ b := by rw [h_eq]
    · -- σ⁻¹ i ≠ a ∧ σ⁻¹ i ∈ S
      right
      constructor
      · intro h_eq
        apply h_ne
        calc σ⁻¹ i = σ⁻¹ (σ a) := by rw [h_eq]
        _ = a := by simp
      · exact h_in
  · -- Backward direction
    intro hmem
    obtain (h_eq | ⟨h_ne, h_in⟩) := hmem
    · -- i = σ b
      left
      calc σ⁻¹ i = σ⁻¹ (σ b) := by rw [h_eq]
      _ = b := by simp
    · -- i ≠ σ a ∧ σ⁻¹ i ∈ S
      right
      constructor
      · intro h_eq
        apply h_ne
        calc i = σ (σ⁻¹ i) := by simp
        _ = σ a := by rw [h_eq]
      · exact h_in

/-- The Markov operator commutes with the permutation action: `P(σ · f) = σ · (P f)`. -/
lemma markovOp_equivariant_johnson (σ : Equiv.Perm (Fin m)) (f : Slice m k → ℝ) :
    markovOp (permAct σ f) = permAct σ (markovOp f) := by
  classical
  ext S
  unfold permAct
  simp only [markovOp_def]
  congr 1
  -- The bijection `(a, b) ↦ (σ⁻¹ a, σ⁻¹ b)` from transitions of `S` to transitions of `σ⁻¹ • S`.
  let e : Equiv (transitions S) (transitions (permOnSlice σ⁻¹ S)) :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ =>
        ⟨⟨σ⁻¹ a, σ⁻¹ b⟩, (transitions_perm_johnson (m := m) (k := k) σ⁻¹ S a b).mp h⟩
      invFun := fun ⟨⟨a', b'⟩, h'⟩ =>
        ⟨⟨σ a', σ b'⟩, by
          have : permOnSlice σ (permOnSlice σ⁻¹ S) = S := permOnSlice_inv' σ S
          rw [← this]
          exact (transitions_perm_johnson (m := m) (k := k) σ (permOnSlice σ⁻¹ S) a' b').mp h'⟩
      left_inv := by intro x; cases x; simp
      right_inv := by intro x; cases x; simp }
  -- Reindex the transition sum.
  refine Fintype.sum_equiv e
    (fun ab => f (permOnSlice σ⁻¹ (step S ab.1.1 ab.1.2 ab.2)))
    (fun ab => f (step (permOnSlice σ⁻¹ S) ab.1.1 ab.1.2 ab.2))
    ?_
  rintro ⟨⟨a, b⟩, h⟩
  simp only [e, Equiv.coe_fn_mk]
  rw [step_perm_johnson (m := m) (k := k) σ⁻¹ S a b h]

end Slice
