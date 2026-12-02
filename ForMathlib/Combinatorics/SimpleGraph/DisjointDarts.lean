import ForMathlib.Data.Multiset.Universe
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Darts and degrees in an edge-disjoint union -/

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V}

/-- A dart of an edge-disjoint union comes from exactly one of the two graphs. -/
def dartSumEquivSup [DecidableRel G.Adj] (h : Disjoint G H) :
    G.Dart ⊕ H.Dart ≃ (G ⊔ H).Dart where
  toFun := Sum.elim
    (fun d => ⟨d.toProd, (sup_adj _ _ _ _).mpr (Or.inl d.adj)⟩)
    (fun d => ⟨d.toProd, (sup_adj _ _ _ _).mpr (Or.inr d.adj)⟩)
  invFun d :=
    if hd : G.Adj d.fst d.snd then Sum.inl ⟨d.toProd, hd⟩
    else Sum.inr ⟨d.toProd, ((sup_adj _ _ _ _).mp d.adj).resolve_left hd⟩
  left_inv := by
    rintro (d | d)
    · rcases d with ⟨p, hadj⟩
      change (if hg : G.Adj p.1 p.2 then Sum.inl (Dart.mk p hg)
        else Sum.inr (Dart.mk p (G := H) (hg hadj).elim) : G.Dart ⊕ H.Dart) = _
      exact dite_eq_left hadj
    · rcases d with ⟨p, hadj⟩
      have hnot : ¬ G.Adj p.1 p.2 := fun hg => (disjoint_left.mp h _ _ hg) hadj
      change (if hg : G.Adj p.1 p.2 then Sum.inl (Dart.mk p hg)
        else Sum.inr (Dart.mk p hadj) : G.Dart ⊕ H.Dart) = _
      exact dite_eq_right hnot
  right_inv := by
    intro d
    by_cases hd : G.Adj d.fst d.snd
    · simp only [dite_eq_left hd, Sum.elim_inl]
    · simp only [dite_eq_right hd, Sum.elim_inr]

@[simp] theorem dartSumEquivSup_inl_toProd [DecidableRel G.Adj] (h : Disjoint G H) (d : G.Dart) :
    (dartSumEquivSup h (Sum.inl d)).toProd = d.toProd := rfl

@[simp] theorem dartSumEquivSup_inr_toProd [DecidableRel G.Adj] (h : Disjoint G H) (d : H.Dart) :
    (dartSumEquivSup h (Sum.inr d)).toProd = d.toProd := rfl

/-- The multiset of values on the union's darts splits according to the source graph. -/
theorem map_darts_sup_of_disjoint {α : Type*} [Fintype G.Dart] [Fintype H.Dart]
    [Fintype (G ⊔ H).Dart] [DecidableRel G.Adj]
    (h : Disjoint G H) (f : (G ⊔ H).Dart → α) (g : G.Dart → α) (k : H.Dart → α)
    (hg : ∀ d, f (dartSumEquivSup h (Sum.inl d)) = g d)
    (hk : ∀ d, f (dartSumEquivSup h (Sum.inr d)) = k d) :
    (Finset.univ : Finset (G ⊔ H).Dart).val.map f =
      (Finset.univ : Finset G.Dart).val.map g + (Finset.univ : Finset H.Dart).val.map k := by
  rw [Finset.map_val_univ_equiv (dartSumEquivSup h), Finset.map_val_univ_sum]
  rw [show (f ∘ dartSumEquivSup h) ∘ Sum.inl = g from funext hg,
      show (f ∘ dartSumEquivSup h) ∘ Sum.inr = k from funext hk]

/-- Degrees add under edge-disjoint union. -/
theorem degree_sup_of_disjoint (v : V) [Fintype (G.neighborSet v)]
    [Fintype (H.neighborSet v)] [Fintype ((G ⊔ H).neighborSet v)]
    (h : Disjoint G H) : (G ⊔ H).degree v = G.degree v + H.degree v := by
  simp only [degree, neighborFinset_sup_of_disjoint v h, Finset.card_disjUnion]

end SimpleGraph
