import Hardness.Feige.Basic

/-!
# Building a `CNF3` from an arbitrary finite clause-index type

`Hardness.HastadKhot.CNF3` indexes its clauses by `Fin numClauses`, while the Feige reduction
produces its clauses indexed by a structured finite type (a sum of products).  `ofIndexed` builds a
`CNF3` from an arbitrary finite index type `ι` and a numbering of `ι`, and satisfaction, the
unsatisfied-clause count, the occurrence count and the 3CNF-5 property are re-expressed as
statements about `ι`.

The numbering `ι ≃ Fin (Fintype.card ι)` is an explicit argument rather than a chosen one, so
the clauses of the constructed formula are determined and can be computed by the encoder.
Counting along the numbering uses `card_filter_equiv`.
-/

noncomputable section

namespace Hardness.Feige

open HastadKhot

variable {Var : Type*}

/-! ## A cardinality transport along an equivalence -/

/-- Filtering along an equivalence does not change the cardinality. -/
theorem card_filter_equiv {γ δ : Type*} [Fintype γ] [Fintype δ] (e : γ ≃ δ)
    (p : δ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card :=
  Finset.card_equiv e (by simp)

/-! ## The formula indexed by an arbitrary finite type -/

/-- The 3-CNF formula with clauses `C i` for `i : ι`, clause `i` placed at position
`numbering i`. -/
def ofIndexed (ι : Type*) [Fintype ι] (numbering : ι ≃ Fin (Fintype.card ι))
    (C : ι → Clause3 Var) : CNF3 Var where
  numClauses := Fintype.card ι
  clause := fun k => C (numbering.symm k)

@[simp] theorem numClauses_ofIndexed (ι : Type*) [Fintype ι]
    (numbering : ι ≃ Fin (Fintype.card ι)) (C : ι → Clause3 Var) :
    (ofIndexed ι numbering C).numClauses = Fintype.card ι := rfl

theorem satBy_ofIndexed {ι : Type*} [Fintype ι] (numbering : ι ≃ Fin (Fintype.card ι))
    {C : ι → Clause3 Var} {τ : Var → Bool} :
    (ofIndexed ι numbering C).SatBy τ ↔ ∀ c, (C c).Sat τ := by
  constructor
  · intro h c
    have hc := h (numbering c)
    simp [ofIndexed] at hc
    exact hc
  · intro h k
    exact h (numbering.symm k)

theorem unsatCount_ofIndexed {ι : Type*} [Fintype ι] (numbering : ι ≃ Fin (Fintype.card ι))
    (C : ι → Clause3 Var) (τ : Var → Bool) :
    unsatCount (ofIndexed ι numbering C) τ = (Finset.univ.filter fun c => ¬ (C c).Sat τ).card :=
  card_filter_equiv numbering.symm (fun c => ¬ (C c).Sat τ)

theorem occCount_ofIndexed [DecidableEq Var] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (numbering : ι ≃ Fin (Fintype.card ι)) (C : ι → Clause3 Var) (x : Var) :
    occCount (ofIndexed ι numbering C) x =
      (Finset.univ.filter fun p : ι × Fin 3 => (C p.1).var p.2 = x).card :=
  card_filter_equiv (numbering.symm.prodCongr (Equiv.refl (Fin 3)))
    (fun p : ι × Fin 3 => (C p.1).var p.2 = x)

/-! ## Consequences -/

theorem unsatFracAt_ofIndexed {ι : Type*} [Fintype ι] (numbering : ι ≃ Fin (Fintype.card ι))
    (C : ι → Clause3 Var) (τ : Var → Bool) :
    unsatFracAt (ofIndexed ι numbering C) τ
      = ((Finset.univ.filter fun c => ¬ (C c).Sat τ).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [unsatFracAt, unsatCount_ofIndexed, numClauses_ofIndexed]

theorem is3CNF5_ofIndexed [DecidableEq Var] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ι → Clause3 Var}
    (numbering : ι ≃ Fin (Fintype.card ι))
    (h : ∀ x : Var, (Finset.univ.filter fun p : ι × Fin 3 => (C p.1).var p.2 = x).card = 5) :
    Is3CNF5 (ofIndexed ι numbering C) := fun x => (occCount_ofIndexed numbering C x).trans (h x)

end Hardness.Feige

end
