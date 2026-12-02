import UniqueGames.DKKMS.Reduction.FoldedGraph

/-!
# DKKMS Section 5.1: the global strategy passes the constraints

For the completeness proof of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?* (Section 5.1): if `x` is an assignment to the variables of the source
`3`-Lin instance, the intended strategy is the global linear functional `⟪x, ·⟫` read off on each
subspace.  This file proves that this strategy passes every constraint of the unfolded graph
(`edge_accepts_globalRes`), and every constraint of the folded graph whose equations `x`
satisfies (`foldedEdge_accepts_globalRes`).

The proof rests on one identity: on a tuple `U` all of whose equations `x` satisfies, the
`(H_U, h_U)`-extension of `⟪x, ·⟫|_R` is `⟪x, ·⟫|_{R + H_U}` (`unfoldFull_globalRes`).
This holds because `h_U` is built so that `h_U(x_e) = b_e`, and `⟪x, x_e⟫ = b_e` is exactly the
statement that `x` satisfies `e`.  So folding does not affect a satisfying assignment.
-/

noncomputable section

namespace UniqueGames.DKKMS


namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## Satisfying assignments -/

open scoped BigOperators
open Boolean

/-- An assignment to the variables satisfies an equation when the pairing with its indicator
gives the right-hand side. -/
def Satisfies (inst : ThreeLin ι E) (x : Space ι) (e : E) : Prop :=
  dotFun x (inst.eqVec e) = inst.rhs e

omit [DecidableEq E] in
/-- Unfolded, this is the `3`-Lin equation itself: the three variables of `e` sum to `b_e`. -/
theorem satisfies_iff {x : Space ι} {e : E} :
    inst.Satisfies x e ↔ ∑ i ∈ inst.vars e, x i = inst.rhs e := by
  rw [Satisfies, inst.dotFun_eqVec]

/-! ## The intended strategy is invisible to folding -/

omit [DecidableEq E] in
/-- **The folding identity.**  On a tuple whose equations `x` satisfies, the `(H_U, h_U)`-extension
of the restriction of `⟪x, ·⟫` is the restriction of `⟪x, ·⟫`.  Equivalently: unfolding does nothing
to a global assignment. -/
theorem unfoldFull_globalRes {U : Finset E} {R : Submodule F2 (Space ι)}
    (hU : inst.Legit U) (hR : R ⊓ inst.eqSpace U = ⊥) {x : Space ι}
    (hx : ∀ e ∈ U, inst.Satisfies x e) :
    unfoldFull hR (globalRes (dotFun x) R)
      = globalRes (dotFun x) (R ⊔ inst.eqSpace U) := by
  refine (eq_extend hR _ _ _ ?_ ?_).symm
  · exact resLE_globalRes _ _
  · rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU hx

omit [DecidableEq E] in
/-- Hence the unfolded assignment at any member is the global one restricted to `L`. -/
theorem unfoldAt_globalRes {U : Finset E} {R L : Submodule F2 (Space ι)}
    (hU : inst.Legit U) (hR : R ⊓ inst.eqSpace U = ⊥)
    (hL : L ≤ R ⊔ inst.eqSpace U) {x : Space ι}
    (hx : ∀ e ∈ U, inst.Satisfies x e) :
    unfoldAt hR (globalRes (dotFun x) R) hL = globalRes (dotFun x) L := by
  rw [unfoldAt, unfoldFull_globalRes hU hR hx, resLE_globalRes]

/-! ## Completeness for the unfolded graph -/

variable {k ell : ℕ}

omit [DecidableEq E] in
/-- **Completeness, unfolded form.**  The global strategy passes the constraint on *every* edge
of `G_unfolded`, with no hypothesis on `x`.

This matches the paper's observation that `G_unfolded` "does not yet make sense because it does
not take into account the constraints imposed by the equations at all".  The equations only enter
through folding, and the folded statement `foldedEdge_accepts_globalRes` needs `x` to satisfy
them. -/
theorem edge_accepts_globalRes (edge : Edge inst k ell) (x : Space ι) :
    edge.Accepts (globalRes (dotFun x) edge.left.L) (globalRes (dotFun x) edge.right.L) := by
  rw [Edge.Accepts, resLE_globalRes]

/-! ## Completeness for the folded graph -/

variable {hthin : inst.PairwiseThin}

open FoldedVertex

/-- The unfolding of the global strategy at a member of a class is the global strategy on that
member's subspace. -/
theorem unfold_globalRes {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) {x : Space ι}
    (hx : ∀ e ∈ a.U, inst.Satisfies x e) :
    unfold (globalRes (dotFun x) c.repSpace) ha = globalRes (dotFun x) a.L :=
  unfoldAt_globalRes a.legit (repSpace_inf ha) (le_sup_repSpace ha) hx

/-- **Completeness, folded form.**  The global strategy passes the aggregate constraint on a
folded edge, provided `x` satisfies the equations of every member of the class at the left
endpoint `edge.left`.

No general-position hypothesis is needed here: the aggregate constraint is verified at each
member directly, rather than being collapsed to one of them. -/
theorem foldedEdge_accepts_globalRes (edge : FoldedEdge hthin k ell) {x : Space ι}
    (hx : ∀ a : AVertex inst k ell, (FoldedVertex.mk a : FoldedVertex hthin k ell) = edge.left →
      ∀ e ∈ a.U, inst.Satisfies x e) :
    edge.Accepts (globalRes (dotFun x) edge.left.repSpace)
      (globalRes (dotFun x) edge.right.L) := by
  intro a ha hnest
  rw [unfold_globalRes ha (hx a ha), resLE_globalRes]

end ThreeLin

end UniqueGames.DKKMS
