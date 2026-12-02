import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite enumeration with a state

Enumerate the possible tuples in order, updating a state at each choice
and emitting a list at each leaf. The counting theorems retain the
multiplicity of repeated outputs.
-/

namespace ForMathlib

variable {α σ β : Type*}

/-- Relate an iteration over a natural range to a list indexed by that range. -/
theorem flatMap_range_eq_flatten_ofFn {α : Type*} (m : ℕ) (h : ℕ → List α)
    (g : Fin m → List α) (hg : ∀ i : Fin m, h i = g i) :
    (List.range m).flatMap h = (List.ofFn g).flatten := by
  rw [List.flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact hg ⟨i, by simpa using h1⟩

/-- Traverse the ordered choices once per level and emit a list at each leaf. -/
def enumerateAfterSteps (choices : List α) (step : σ → α → σ) (emit : σ → List β) :
    ℕ → σ → List β
  | 0, s => emit s
  | k + 1, s =>
    choices.flatMap fun a => enumerateAfterSteps choices step emit k (step s a)

/-- A list-valued output transformation can be applied at each leaf. -/
theorem flatMap_enumerateAfterSteps {γ : Type*}
    (choices : List α) (step : σ → α → σ) (emit : σ → List β) (encode : β → List γ) :
    ∀ (k : ℕ) (s : σ),
      (enumerateAfterSteps choices step emit k s).flatMap encode =
        enumerateAfterSteps choices step (fun t => (emit t).flatMap encode) k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    rw [enumerateAfterSteps, enumerateAfterSteps, List.flatMap_assoc]
    simp only [ih]

theorem countP_enumerateAfterSteps [Fintype α] {n : ℕ} (e : Fin n ≃ α)
    (step : σ → α → σ) (emit : σ → List β) (p : β → Bool) :
    ∀ (k : ℕ) (s : σ),
      (enumerateAfterSteps (List.ofFn e) step emit k s).countP p =
        ∑ a : Fin k → α, (emit ((List.ofFn a).foldl step s)).countP p := by
  intro k
  induction k with
  | zero =>
    intro s
    rw [Fintype.sum_unique]
    simp [enumerateAfterSteps]
  | succ k ih =>
    intro s
    rw [enumerateAfterSteps, List.countP_flatMap, List.ofFn_eq_map, List.map_map,
      ← Fin.sum_univ_def]
    simp only [← List.ofFn_eq_map]
    let value (a : α) := (enumerateAfterSteps (List.ofFn e) step emit k (step s a)).countP p
    change (∑ i, value (e i)) =
      ∑ a : Fin (k + 1) → α, (emit ((List.ofFn a).foldl step s)).countP p
    rw [e.sum_comp value, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [show value a = _ from ih (step s a)]
    refine Finset.sum_congr rfl (fun tail _ => ?_)
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, List.foldl_cons]

/-- Constant-length emissions give an exact output length, with one block per tuple. -/
theorem length_enumerateAfterSteps [Fintype α] {n : ℕ} (e : Fin n ≃ α)
    (step : σ → α → σ) (emit : σ → List β) {l : ℕ} (hlen : ∀ s, (emit s).length = l)
    (k : ℕ) (s : σ) :
    (enumerateAfterSteps (List.ofFn e) step emit k s).length =
      Fintype.card (Fin k → α) * l := by
  rw [← List.countP_true, countP_enumerateAfterSteps]
  simp only [List.countP_true, hlen, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

end ForMathlib
