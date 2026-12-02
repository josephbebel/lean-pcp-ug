import Grassmann.Graph.Interval

/-!
# Transporting a set through the Definition 1.6 isomorphism

`grIntervalEquiv` identifies the interval `Gr_{k,ℓ}[A,B]` of Definition 1.6 of Khot–Minzer–Safra
(*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006) with the
lower-order Grassmann graph `Gr_{k-a-b, ℓ-a}` on `B ⧸ A`.  This file maps a set
`S ⊆ Gr_{k,ℓ}[A,B]` across it (`grIntervalImage`) and computes what happens to the three
quantities Fact 1.7 needs: the cardinality, the number of edges inside `S`, and hence the inside
mass.

The inside mass is not preserved: the two graphs have different degrees, and it is multiplied by
the ratio `grDegree t s / grDegree ell m` (`grInsideMass_grIntervalImage`).  That ratio is the
Definition 1.6 stay probability (`grDegree_div_grDegree_eq_grStayProb`, in
`Grassmann.Pseudorandom.Fact17`).
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## Inside counts travel along relation-preserving injections -/

/-- **Inside counts transfer along an injection that preserves the relation on the
transported set.**  This is the combinatorial content of "the induced subgraph on
`Gr_{k,ℓ}[A,B]` *is* the lower-order Grassmann graph". -/
theorem sum_card_filter_map {α β : Type*} (f : α ↪ β) (T : Finset α)
    (R : α → α → Prop) [DecidableRel R] (R' : β → β → Prop) [DecidableRel R']
    (hR : ∀ x ∈ T, ∀ y ∈ T, (R' (f x) (f y) ↔ R x y)) :
    (∑ y ∈ T.map f, ((T.map f).filter (R' y)).card) = ∑ x ∈ T, (T.filter (R x)).card := by
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.filter_map, Finset.card_map]
  exact congrArg Finset.card (Finset.filter_congr fun y hy => hR x hx y hy)

section Transport

variable [Finite V]

open Boolean
open Classical in
/-- The image of `S` in the interval graph `Gr_{k-a-b, ℓ-a}` on `B ⧸ A`.  Only the part of
`S` lying in the interval is mapped; for `S ⊆ Gr_{k,ℓ}[A,B]` that is all of `S`. -/
def grIntervalImage {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) (S : Finset (GrVertex ell V)) :
    Finset (GrVertex t (intervalAmbient A B)) :=
  (S.subtype fun L : GrVertex ell V => A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B).map
    (grIntervalEquiv hAB ha hell).toEmbedding

open Boolean
open Classical in
/-- Restricting `S` to the interval loses nothing when `S` already lies in the slice. -/
theorem subtype_map_grSlice {A B : Submodule F2 V} {S : Finset (GrVertex ell V)}
    (hSsub : S ⊆ grSlice ell A B) :
    (S.subtype fun L : GrVertex ell V => A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B).map
        (Function.Embedding.subtype _) = S :=
  Finset.subtype_map_of_mem fun _ hL => mem_grSlice.1 (hSsub hL)

open Boolean
open Classical in
/-- The transport is injective on `S`, so the cardinality is unchanged. -/
theorem card_grIntervalImage {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) {S : Finset (GrVertex ell V)}
    (hSsub : S ⊆ grSlice ell A B) :
    (grIntervalImage hAB ha hell S).card = S.card := by
  rw [grIntervalImage, Finset.card_map, ← Finset.card_map (Function.Embedding.subtype _),
    subtype_map_grSlice hSsub]

open Boolean
open Classical in
/-- **The edges of `Gr_{k,ℓ}` inside `S` are exactly the edges of the interval graph inside
its image.**  The hypothesis `0 < t` comes from `grIntervalEquiv_adjacent_iff`, which fails at
`t = 0`. -/
theorem grInsideCount_grIntervalImage {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) (ht : 0 < t)
    {S : Finset (GrVertex ell V)} (hSsub : S ⊆ grSlice ell A B) :
    grInsideCount (grIntervalImage hAB ha hell S) = grInsideCount S := by
  have hdown := sum_card_filter_map
    (Function.Embedding.subtype fun L : GrVertex ell V =>
      A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B)
    (S.subtype fun L : GrVertex ell V => A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B)
    (fun L L' => GrVertex.Adjacent L.1 L'.1) GrVertex.Adjacent (fun _ _ _ _ => Iff.rfl)
  have hup := sum_card_filter_map (grIntervalEquiv hAB ha hell).toEmbedding
    (S.subtype fun L : GrVertex ell V => A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B)
    (fun L L' => GrVertex.Adjacent L.1 L'.1) GrVertex.Adjacent
    (fun L _ L' _ => grIntervalEquiv_adjacent_iff hAB ha hell ht L L')
  rw [subtype_map_grSlice hSsub] at hdown
  rw [grInsideCount, grIntervalImage, hup, ← hdown, grInsideCount]

/-! ## The inside mass picks up the degree ratio -/

/-- Rescaling a mass when only the normalizing degree changes. -/
theorem div_mul_div_cancel_degree {c d d' n : ℝ} (hd : d ≠ 0) (hd' : d' ≠ 0) (hn : n ≠ 0) :
    c / (d * n) = (d' / d) * (c / (d' * n)) := by
  field_simp

/-- **The Definition 1.6 transport multiplies the inside mass by the degree ratio.**  Both
graphs see the same edges inside `S`, but the interval graph has degree `grDegree t s`
against the ambient `grDegree ell m`. -/
theorem grInsideMass_grIntervalImage {A B : Submodule F2 V} (hAB : A ≤ B) {a t m s : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) (ht : 0 < t) (hs : 0 < s)
    (hm : 0 < m) {S : Finset (GrVertex ell V)} (hS : S.Nonempty)
    (hSsub : S ⊆ grSlice ell A B) :
    grInsideMass m S =
      ((grDegree t s : ℝ) / (grDegree ell m : ℝ)) *
        grInsideMass s (grIntervalImage hAB ha hell S) := by
  have hell_pos : 0 < ell := by omega
  have hd : ((grDegree ell m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (grDegree_pos hell_pos hm).ne'
  have hd' : ((grDegree t s : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (grDegree_pos ht hs).ne'
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hS).ne'
  rw [grInsideMass, grInsideMass, grInsideCount_grIntervalImage hAB ha hell ht hSsub,
    card_grIntervalImage hAB ha hell hSsub]
  exact div_mul_div_cancel_degree hd hd' hn

end Transport

end Grassmann
