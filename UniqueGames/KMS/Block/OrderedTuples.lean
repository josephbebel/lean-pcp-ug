import UniqueGames.KMS.Outer.Repetition
import UniqueGames.KMS.Block.GameRealization
import UniqueGames.KMS.Transitive.Duplicate

/-!
# Ordered equation tuples in the KMS block game

In Section 4 of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann Graphs*,
the blocks are indexed by ordered legitimate tuples of equations, whereas the game
`globalBlockGame` here indexes them by the underlying sets of equations. The block space, the side
conditions and the constraints depend on a tuple only through its set of equations, so the game on
ordered tuples (`orderedTupleBlockGame`) is the `k!`-fold duplicate of the set-indexed game. This
file defines it and proves that it has a `(j, δ)`-coloring if and only if the set-indexed game does.
-/

namespace UniqueGames.KMS
namespace OuterPoints

noncomputable section

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Grassmann.Pseudorandom
open UniqueGames.KMS.TransitiveGame Boolean

/-- The orderings of a legitimate equation set `U`: maps `Fin k → E` with image `U`. -/
abbrev OrderedEquationEnumeration
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    (inst : ThreeLin ι E) (k : ℕ) (U : LegitTuple inst k) :=
  {es : Fin k → E // Finset.univ.image es = U.1}

/-- A legitimate equation set has exactly `k!` ordered enumerations. -/
theorem orderedEquationEnumeration_card
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    (inst : ThreeLin ι E) (k : ℕ) (U : LegitTuple inst k) :
    Fintype.card (OrderedEquationEnumeration inst k U) = k.factorial := by
  classical
  have hfilter :
      (Finset.univ.filter (fun es : Fin k → E =>
        Finset.univ.image es = U.1)).card =
          Fintype.card (OrderedEquationEnumeration inst k U) := by
    simpa [OrderedEquationEnumeration] using
      (Finset.card_subtype
        (p := fun es : Fin k → E => Finset.univ.image es = U.1)
        (s := (Finset.univ : Finset (Fin k → E)))).symm
  rw [← hfilter]
  exact orderedImageFiber_card_eq_factorial (card_of_mem_legitTuples U.2)

/-- An equivalence between the orderings of a legitimate equation set and `Fin k!`. -/
def orderedTupleVertexEnumEquivFin
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    (inst : ThreeLin ι E) (k : ℕ) (U : LegitTuple inst k) :
    OrderedEquationEnumeration inst k U ≃ Fin k.factorial :=
  Fintype.equivFinOfCardEq (orderedEquationEnumeration_card inst k U)

/-- The vertices of the KMS game on ordered tuples: a legitimate equation set, an ordering of it,
and a vertex of its block. -/
abbrev OrderedGlobalBlockVertex
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    (inst : ThreeLin ι E) (ell k : ℕ) :=
  Σ U : LegitTuple inst k,
    OrderedEquationEnumeration inst k U × BlockVertex inst ell k U.1

/-- The vertices of the game on ordered tuples are `k!` copies of the set-indexed vertices. -/
def orderedTupleVertexEquiv
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    (inst : ThreeLin ι E) (ell k : ℕ) :
    OrderedGlobalBlockVertex inst ell k ≃
      Fin k.factorial × GlobalBlockVertex inst ell k where
  toFun x :=
    (orderedTupleVertexEnumEquivFin inst k x.1 x.2.1, ⟨x.1, x.2.2⟩)
  invFun y :=
    ⟨y.2.1, (orderedTupleVertexEnumEquivFin inst k y.2.1).symm y.1, y.2.2⟩
  left_inv := by
    intro x
    rcases x with ⟨U, es, v⟩
    simp [orderedTupleVertexEnumEquivFin]
  right_inv := by
    intro y
    rcases y with ⟨i, ⟨U, v⟩⟩
    simp [orderedTupleVertexEnumEquivFin]

/-- The KMS game on ordered tuples: the `k!`-fold duplicate of `globalBlockGame`, reindexed by
`orderedTupleVertexEquiv`. Each edge is determined by the underlying equation sets and block
vertices. -/
def orderedTupleBlockGame
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    {ell k : ℕ} (inst : ThreeLin ι E)
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) :
    Game (OrderedGlobalBlockVertex inst ell k) (2 ^ ell) (2 ^ (ell - 1)) :=
  reindexGame (orderedTupleVertexEquiv inst ell k).symm
    (duplicateGame (globalBlockGame hthin hell))

/-- The game on ordered tuples has a `(j, δ)`-coloring if and only if the set-indexed game
`globalBlockGame` has one. -/
theorem orderedTupleBlockGame_hasJDeltaColoring_iff
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    {ell k j : ℕ} {δ : ℝ} (inst : ThreeLin ι E)
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) :
    (∃ X : Finset (OrderedGlobalBlockVertex inst ell k),
      ∃ A : OrderedGlobalBlockVertex inst ell k → Finset (Fin (2 ^ ell)),
        GlobalColoring.JDeltaColoring
          (orderedTupleBlockGame inst hthin hell) X A j δ) ↔
    (∃ X : Finset (GlobalBlockVertex inst ell k),
      ∃ A : GlobalBlockVertex inst ell k → Finset (Fin (2 ^ ell)),
        GlobalColoring.JDeltaColoring
          (globalBlockGame hthin hell) X A j δ) := by
  change
    (∃ X : Finset (OrderedGlobalBlockVertex inst ell k),
      ∃ A : OrderedGlobalBlockVertex inst ell k → Finset (Fin (2 ^ ell)),
        GlobalColoring.JDeltaColoring
          (reindexGame (orderedTupleVertexEquiv inst ell k).symm
            (duplicateGame (globalBlockGame hthin hell))) X A j δ) ↔ _
  exact (reindex_hasJDeltaColoring_iff
    (orderedTupleVertexEquiv inst ell k).symm
    (duplicateGame (globalBlockGame hthin hell))).trans
      (duplicate_hasJDeltaColoring_iff (globalBlockGame hthin hell)
        (Nat.factorial_pos k))

end
end OuterPoints
end UniqueGames.KMS
