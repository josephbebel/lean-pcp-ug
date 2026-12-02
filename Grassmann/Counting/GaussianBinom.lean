import Grassmann.Counting.GrCard
import Grassmann.Affine.Flat.QuotientCounts

/-!
# `grCard` and the affine-Grassmann Gaussian binomial

The library has two counting layers for subspaces over `F₂`. The one in `Grassmann.Affine`
provides:

* `Grassmann.Affine.LinFlat.gaussianBinom K V d` (module `Grassmann.Affine.Flat.Carrier`): the
  number of `d`-dimensional subspaces of `V`, over an arbitrary field;
* `gaussianBinom_eq_of_linearEquiv` / `gaussianBinom_eq_of_finrank_eq`
  (module `Grassmann.Affine.Flat.QuotientCounts`): it depends only on the dimension;
* `aboveEquivQuotient` / `card_above_eq_gaussianBinom_quotient`: the flats *above* a fixed
  `t`-flat are the `(h-t)`-subspaces of the quotient, so their number is a Gaussian binomial of
  `V ⧸ W`;
* `finrank_quotient`, `gaussianBinom_quotient_eq_of_same_finrank`,
  `card_containing_eq_gaussianBinom_quotient`;
* module `Grassmann.Affine.Graph.Degree`: the degree of the Grassmann graph.

`PCP.RazSafra.Consolidation.CodeAssignment` uses `card_above_eq_gaussianBinom_quotient`.

This file shows that the two layers agree, and fixes the dictionary:

* `grVertexEquivLinFlat`: `GrVertex ell V` (a subtype) and `LinFlat F2 V ell` (a structure) name
  the same objects;
* `card_grVertex_eq_gaussianBinom` and `grCard_eq_gaussianBinom`: the `grCard` of
  `Grassmann.Counting.GrCard` is `Grassmann.Affine.LinFlat.gaussianBinom` at the model space;
* `card_zoom_top_eq_card_above`: `Grassmann.card_zoom_eq_grCard` at `W = ⊤` and
  `Grassmann.Affine.LinFlat.card_above_eq_gaussianBinom_quotient` compute the same number, each
  through its own quotient correspondence.

## What `Grassmann.Counting.GrCard` adds

`Grassmann.Counting.GrCard` re-derives the two counts above (to show the agreement), but its
purpose is arithmetic that neither mathlib nor `Grassmann.Affine` contains:

* the incidence recursion `grCard n ℓ · (2^ℓ - 1) = (2^n - 1) · grCard (n-1) (ℓ-1)`
  (`grCard_mul_pow_sub_one`), proved by double counting pairs `(v, L)` with `0 ≠ v ∈ L`;
* the union bounds built on it (`card_meets_le`, `density_meets_le`, `card_meetsWithin_le`,
  `density_meetsWithin_le`, `card_meets_above_le`), which are what Sections 3.1, 3.2 and 4.2 of
  Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?",
  use.

`Grassmann.Affine.Graph.Degree` has the *degree* formula
`card_neighbor_eq_gaussianBinom_mul_quotient_sub_one`, which is a different statement (it counts
Grassmann-graph neighbours, not spaces meeting a fixed subspace) and does not give the recursion.

## Implementation notes

1. `LinFlat` is a *structure* and `GrVertex` a *subtype*, so every statement needs transport
   along `grVertexEquivLinFlat`; the two are not defeq.
2. The `Grassmann.Affine` counting lemmas take `[Fintype V]` and are phrased in `Fintype.card`,
   while `Grassmann.GrVertex` carries `[Finite V]` and derives its `Fintype` instance by
   `Fintype.ofFinite`. Mixing the two invites the usual `instDecidableEq`-style instance
   mismatch; `Nat.card` (which takes no instance argument) makes the comparison below go
   through, and is why `Grassmann.Counting.GrCard` is stated in `Nat.card`.
3. `Grassmann.Affine.Flat.Basic` imports `PCP.LDT.IncidenceSampler`, so importing
   `Grassmann.Affine` brings in part of the `PCP` library. That dependency is confined to this
   file; the other `Grassmann.Counting` modules do not import `Grassmann.Affine`.
-/

noncomputable section

namespace Grassmann

open Boolean Boolean Grassmann.Affine Boolean

universe u

section Dictionary

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-- `GrVertex ell V` and `LinFlat F2 V ell` name the same objects: a submodule together with a
proof that its rank is `ell`.  One is a subtype, the other a structure. -/
def grVertexEquivLinFlat (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] :
    GrVertex ell V ≃ LinFlat F2 V ell where
  toFun L := ⟨(L : Submodule F2 V), L.2⟩
  invFun W := ⟨W.carrier, W.finrank_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Grassmannian cardinality `Nat.card (GrVertex ell V)` is the Gaussian binomial
`Grassmann.Affine.LinFlat.gaussianBinom F2 V ell`. -/
theorem card_grVertex_eq_gaussianBinom [Fintype V] (ell : ℕ) :
    Nat.card (GrVertex ell V) = LinFlat.gaussianBinom F2 V ell := by
  rw [Nat.card_congr (grVertexEquivLinFlat ell V), Nat.card_eq_fintype_card]
  rfl

end Dictionary

/-- `grCard n ℓ`, the number of `ℓ`-subspaces of the model space `Fin n → F₂`, is the Gaussian
binomial `LinFlat.gaussianBinom F2 (Fin n → F2) ℓ`. -/
theorem grCard_eq_gaussianBinom (n ell : ℕ) :
    grCard n ell = LinFlat.gaussianBinom F2 (Fin n → F2) ell :=
  card_grVertex_eq_gaussianBinom ell

section Agreement

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
variable {q ell : ℕ}

/-- **The two zoom counts agree.**  `Grassmann.card_zoom_eq_grCard` (via `grQuotientEquiv` and the
model space) and `Grassmann.Affine.LinFlat.card_above_eq_gaussianBinom_quotient` (via
`aboveEquivQuotient`) compute the same number of `ℓ`-spaces above a fixed `q`-space. -/
theorem card_zoom_top_eq_card_above (Q : Submodule F2 V) (hQ : Module.finrank F2 Q = q)
    (hq : q ≤ ell) :
    (zoom ell Q (⊤ : Submodule F2 V)).card
      = Fintype.card (LinFlat.Above (⟨Q, hQ⟩ : LinFlat F2 V q) ell) := by
  classical
  rw [card_zoom_eq_grCard le_top hQ hq, LinFlat.card_above_eq_gaussianBinom_quotient hq,
    ← card_grVertex_eq_gaussianBinom (V := V ⧸ Q) (ell - q)]
  refine (card_grVertex_eq_grCard ?_).symm
  have h := LinFlat.finrank_quotient (⟨Q, hQ⟩ : LinFlat F2 V q)
  simpa [finrank_top] using h

end Agreement

end Grassmann
