import Hardness.Feige.Theorem211.Codec

/-!
# Formulas given as clause lists

A `CNFB` presented as an explicit list of clauses, with its satisfaction, unsatisfied-clause
count and occurrence count expressed through the list. The writer `Hardness.Feige.DinurCNF.W.writer`
emits clauses in list order, so its output is described in this form.
-/

noncomputable section

namespace Hardness.Feige.DinurCNF

/-- A clause: three literals, each a variable with the value that makes it true. -/
abbrev Cl : Type := Fin 3 → ℕ × Bool

/-- The clause is satisfied by `τ`. -/
def Cl.Sat (τ : ℕ → Bool) (c : Cl) : Prop := ∃ i, τ (c i).1 = (c i).2

instance (τ : ℕ → Bool) (c : Cl) : Decidable (Cl.Sat τ c) := inferInstanceAs (Decidable (∃ _, _))

/-- A clause from its three literals. -/
def Cl.mk3 (a b c : ℕ × Bool) : Cl := ![a, b, c]

theorem Cl.sat_mk3 (τ : ℕ → Bool) (a b c : ℕ × Bool) :
    Cl.Sat τ (Cl.mk3 a b c) ↔ τ a.1 = a.2 ∨ τ b.1 = b.2 ∨ τ c.1 = c.2 := by
  simp [Cl.Sat, Cl.mk3, Fin.exists_fin_succ]

/-- The number of the three slots of `c` carrying variable `x`. -/
def Cl.occ (x : ℕ) (c : Cl) : ℕ := (Finset.univ.filter fun i => (c i).1 = x).card

/-- The formula with the clauses of `L`, in order. -/
def ofList (L : List Cl) : CNFB where
  numClauses := L.length
  var k i := (L.get k i).1
  sign k i := (L.get k i).2

theorem ofList_numClauses (L : List Cl) : (ofList L).numClauses = L.length := rfl

theorem ofList_clauseSat (L : List Cl) (τ : ℕ → Bool) (k : Fin (ofList L).numClauses) :
    (ofList L).ClauseSat τ k ↔ Cl.Sat τ (L.get k) := Iff.rfl

theorem ofList_sat_iff (L : List Cl) (τ : ℕ → Bool) :
    (ofList L).Sat τ ↔ ∀ c ∈ L, Cl.Sat τ c := by
  constructor
  · intro h c hc
    obtain ⟨k, rfl⟩ := List.get_of_mem hc
    exact h k
  · intro h k
    exact h _ (List.get_mem _ _)

theorem countP_eq_sum {α : Type} (p : α → Prop) [DecidablePred p] (L : List α) :
    L.countP (fun c => decide (p c)) = (L.map fun c => if p c then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    by_cases h : p a <;> simp [h]; omega

theorem sum_fin_get {α : Type} (f : α → ℕ) (L : List α) :
    ∑ k : Fin L.length, f (L.get k) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    show ∑ k : Fin (L.length + 1), f ((a :: L).get k) = _
    rw [Fin.sum_univ_succ]; simp [ih]

theorem ofList_unsatCount (L : List Cl) (τ : ℕ → Bool) :
    (ofList L).unsatCount τ = L.countP fun c => decide (¬ Cl.Sat τ c) := by
  classical
  unfold CNFB.unsatCount
  rw [Finset.card_filter, countP_eq_sum, ← sum_fin_get]
  exact Finset.sum_congr rfl fun k _ => rfl

theorem ofList_occ (L : List Cl) (x : ℕ) :
    ((ofList L).occ x).card = (L.map (Cl.occ x)).sum := by
  classical
  rw [← sum_fin_get]
  unfold CNFB.occ
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Cl.occ, Finset.card_filter]
  rfl

end Hardness.Feige.DinurCNF

end
