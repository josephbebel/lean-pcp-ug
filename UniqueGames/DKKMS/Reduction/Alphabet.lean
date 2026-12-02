import Grassmann.Subspace.LocalFun
import UniqueGames.DKKMS.Reduction.FoldedGame

/-!
# The alphabet of the reduction has size `2^ℓ`

`Statements.BundledGame` is an unweighted `LabelCover` whose alphabets are `Fin sA` and `Fin sB`,
while the games of the Dinur–Khot–Kindler–Minzer–Safra (DKKMS) reduction label a vertex by a
linear function on its subspace (`LocalFun L`).  Turning one into the other needs an identification
`LocalFun L ≃ Fin (2^ℓ)` when `dim L = ℓ`, which this file supplies (`localFunEquivFin`), together
with the indexing of the `B` vertices by `Fin nB` (`bVertexEquivFin`).

The count follows from two mathlib facts: the dual of a space has the same dimension as the space
(`Module.finrank_linearMap_self`), and a finite module over a finite field has `|K|^dim` elements
(`Module.natCard_eq_pow_finrank`).  It is stated with `Nat.card` to avoid the `Fintype`-instance
mismatch that `Fintype.card` on a subtype invites.

`UniqueGames.DKKMS.MainResult.Packaging` uses these identifications to write `G_folded` as a
`WeightedBundledGame`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-- `|F₂| = 2`, in the `Nat.card` form the counting lemma produces. -/
theorem natCard_F2 : Nat.card F2 = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- **The alphabet of a vertex has `2^{dim}` elements.**  The dual of `L` has the dimension of
`L`, and a finite `F₂`-module of dimension `d` has `2^d` elements. -/
theorem natCard_localFun (L : Submodule F2 V) [Module.Finite F2 L] :
    Nat.card (LocalFun L) = 2 ^ Module.finrank F2 L := by
  rw [Module.natCard_eq_pow_finrank (K := F2) (V := LocalFun L), natCard_F2,
    Module.finrank_linearMap_self]

/-- **The whole dual has `2^n` elements.**  Same computation as `natCard_localFun`, at the
ambient space rather than a subspace; this is the size of the set a union bound over "all global
linear functions" ranges over. -/
theorem natCard_dual [Module.Finite F2 V] :
    Nat.card (V →ₗ[F2] F2) = 2 ^ Module.finrank F2 V := by
  rw [Module.natCard_eq_pow_finrank (K := F2) (V := V →ₗ[F2] F2), natCard_F2,
    Module.finrank_linearMap_self]

/-- **The alphabet is `Fin (2^ℓ)`.**  An equivalence `LocalFun L ≃ Fin (2^ℓ)` when
`dim L = ℓ`.  The choice of bijection is arbitrary, which is harmless because the constraint is
transported along it. -/
def localFunEquivFin {L : Submodule F2 V} [Finite V] [Module.Finite F2 L] {ell : ℕ}
    (h : Module.finrank F2 L = ell) : LocalFun L ≃ Fin (2 ^ ell) := by
  classical
  haveI : Finite L := Subtype.finite
  haveI : Finite (LocalFun L) :=
    Finite.of_injective (fun f : LocalFun L => (f : L → F2)) DFunLike.coe_injective
  haveI : Fintype (LocalFun L) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, natCard_localFun L, h])

/-! ## The alphabets of `G_folded`

Both endpoints of the reduction carry their dimension as a field, so the identification applies
directly: a class is labelled by a function on its representative, which has dimension `ℓ`, and a
`B` vertex by a function on a space of dimension `ℓ-1`.
-/

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ}

/-- **The `A`-side alphabet is `Fin (2^ℓ)`.** -/
def foldedAlphabetEquiv {hthin : inst.PairwiseThin} (c : FoldedVertex hthin k ell) :
    LocalFun c.repSpace ≃ Fin (2 ^ ell) :=
  localFunEquivFin (FoldedVertex.finrank_repSpace c)

/-- **The `B`-side alphabet is `Fin (2^{ℓ-1})`.** -/
def bAlphabetEquiv (b : BVertex ι ell) : LocalFun b.L ≃ Fin (2 ^ (ell - 1)) :=
  localFunEquivFin b.finrank_L

/-! ## Indexing the vertices

`BundledGame` indexes its two sides by `Fin nA` and `Fin nB`.  Both vertex types are finite: an
`AVertex` is determined by its tuple and subspace (`instFiniteAVertex`, in
`UniqueGames.DKKMS.MainResult.Section53`) and `Ã` is a quotient of it, and a `BVertex` is
determined by its variable set and subspace.  So each is equivalent to `Fin` of its cardinality.

Realizing the weighted game as a uniform edge multiset is a separate matter: it needs the weights
to be rational, and so `β` rational.
-/

omit [Fintype ι] in
/-- A `B`-vertex is determined by its variable set and its subspace; the remaining fields are
propositions. -/
theorem BVertex.ext' {b b' : BVertex ι ell} (hV : b.V = b'.V) (hL : b.L = b'.L) : b = b' := by
  cases b
  cases b'
  cases hV
  cases hL
  rfl

omit [Fintype ι] in
instance instFiniteBVertex [Finite ι] [Finite (Space ι)] : Finite (BVertex ι ell) := by
  classical
  have : Finite (Submodule F2 (Space ι)) :=
    Finite.of_injective (fun p : Submodule F2 (Space ι) => (p : Set (Space ι)))
      SetLike.coe_injective
  exact Finite.of_injective (fun b : BVertex ι ell => (b.V, b.L))
    fun b b' h => BVertex.ext' (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **The `B` side is indexed by `Fin nB`.** -/
noncomputable def bVertexEquivFin [Finite ι] [Finite (Space ι)] :
    BVertex ι ell ≃ Fin (Nat.card (BVertex ι ell)) := by
  classical
  haveI : Fintype (BVertex ι ell) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := BVertex ι ell)).symm

end ThreeLin

end UniqueGames.DKKMS
