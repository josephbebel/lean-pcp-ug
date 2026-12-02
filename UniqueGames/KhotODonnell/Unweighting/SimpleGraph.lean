import UniqueGames.KhotODonnell.Unweighting.DiagonalFree
import UniqueGames.KhotODonnell.Unweighting.Blowup

/-!
# Realizing a weighted, zero-diagonal instance as a *simple* graph

This module states the unweighting theorem proved in `UniqueGames.KhotODonnell.Unweighting.Blowup`,
in the form used by `UniqueGames.DKKMS.Applications.MaxCutGain`.

## The statement

`exists_bundledGraph_of_diagFree`: a `BundledNegProbOp` (a weighted edge distribution, the form in
which Khot–O'Donnell define Max-Cut-Gain instances) whose operator has a zero diagonal can be
replaced, up to an arbitrarily small additive `eta` in both directions, by an unweighted
`UniqueGames.DKKMS.BundledGraph`.

Both directions are needed, and the same graph must serve both.  The completeness half on its own
is satisfied by the two-vertex graph `K₂` (max cut `1`, and `cutFraction ≤ 1` always), so it
carries no content in isolation.  The content is that one graph neither loses the good cut nor
creates a better one.

## The zero-diagonal hypothesis is necessary

Without `hdiag` the statement is false.  `UniqueGames.KhotODonnell.NegProbOp.selfLoop`, one vertex
with one self-loop, has `cutFraction s = 0` for every `s` (`cutFraction_selfLoop`), while every
`UniqueGames.DKKMS.BundledGraph` has a cut of at least half its edges, hence max cut `≥ 1/2`.  So for
`eta < 1/2` no graph can satisfy the second conjunct against `selfLoop`.  The same instance shows
that the multilinear relaxation cannot be rounded when the diagonal is nonzero
(`NegProbOp.exists_relaxedCut_gt_cutFraction`).

The hypothesis is attainable: `UniqueGames.KhotODonnell.exists_bundledNegProbOp_weighted_diagFree`
(in `UniqueGames.KhotODonnell.Unweighting.DiagonalFree`) produces a zero-diagonal instance carrying
the Khot–O'Donnell YES/NO bounds, at a cost of `δ` on each side, for every `δ > 0`.

## Results

* `NegProbOp.nonempty` / `BundledNegProbOp.n_pos` — the vertex set is nonempty (`total_abs` would
  read `0 = 1` otherwise).  The blow-up needs this, since `UniqueGames.DKKMS.BundledGraph` has a
  nonempty edge set.
* `exists_bundledGraph_of_diagFree`, proved by
  `UniqueGames.KhotODonnell.Blowup.exists_bundledGraph`.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

/-- **A Max-Cut-Gain instance has at least one vertex.**  Its edge distribution has total mass
`1`, and an empty sum is `0`. -/
lemma NegProbOp.nonempty {V : Type*} [Fintype V] (P : NegProbOp V) : Nonempty V := by
  by_contra h
  have : IsEmpty V := not_nonempty_iff.mp h
  have hsum := P.total_abs
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  norm_num at hsum

/-- **A bundled Max-Cut-Gain instance has a positive number of vertices.** -/
lemma BundledNegProbOp.n_pos (P : BundledNegProbOp) : 0 < P.n := by
  have h := P.op.nonempty
  simpa using Fintype.card_pos_iff.mpr h

/-- **Unweighting: a zero-diagonal weighted instance is an unweighted graph, up to `eta`.**  There
is a `UniqueGames.DKKMS.BundledGraph` `H` such that every cut `s` of `P` has a cut `t` of `H` with
`P.cutFraction s - eta ≤ H.cutFraction t`, and every cut `t` of `H` has a cut `s` of `P` with
`H.cutFraction t ≤ P.cutFraction s + eta`.  Both conjuncts refer to the same `H`; see the module
docstring for why that matters, and for why the zero-diagonal hypothesis cannot be dropped.

**The construction** (`UniqueGames.KhotODonnell.Unweighting.Blowup`).  Round the edge
weights at a power of two, `mult p := ⌊w p · 2 ^ L⌋₊` (cost `eta/8`), and realize each density
`mult p / 2 ^ L` exactly as a set `D p` of sign patterns (`QuasirandomField.exists_card_eq`).
Blow each vertex up into a copy of a finite field `F` of characteristic two with `K = 2 ^ k`
elements, and install between the copies at `v` and `u` the explicit additive-character pattern
`QuasirandomField.ind κ (D (v, u))`, whose cut-norm distance to the constant pattern of the same
density is at most `2 ^ L · K² / √K` (`QuasirandomField.abs_sum_ind_sub_density_le`).  Dividing by
`K²` the error is `2 ^ L / √K`: the blob size cancels, so `K` is chosen last.  No diagonal pair is
used, so the graph has no self-loops.
-/
theorem exists_bundledGraph_of_diagFree (P : BundledNegProbOp) (hdiag : ∀ a, P.op.A a a = 0)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ H : DKKMS.BundledGraph,
      (∀ s : Fin P.n → Bool, ∃ t : Fin H.n → Bool, P.op.cutFraction s - eta ≤ H.cutFraction t) ∧
      (∀ t : Fin H.n → Bool, ∃ s : Fin P.n → Bool, H.cutFraction t ≤ P.op.cutFraction s + eta) := by
  exact Blowup.exists_bundledGraph P hdiag heta

end

end UniqueGames.KhotODonnell
