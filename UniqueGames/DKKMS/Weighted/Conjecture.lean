import UniqueGames.DKKMS.Weighted.Bundled
import UniqueGames.DKKMS.Weighted.Uniform
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Unique Games Conjecture over the weighted target

`UniqueGames.DKKMS.UniqueGamesConjecture` is stated over `BundledGame`, whose value is the
**uniform** average over `edges : Finset (Fin nA × Fin nB)`. The games built by the DKKMS
(Dinur–Khot–Kindler–Minzer–Safra) reduction have a non-uniform edge distribution, and a `Finset`
of endpoint pairs has no multiplicity with which to encode it (`UniqueGames.DKKMS.Weighted.Uniform`
discusses this). `UniqueGames.DKKMS.Weighted.Bundled` therefore introduces `WeightedBundledGame`,
the `Fin`-indexed weighted counterpart of `BundledGame`, and the weighted statements
(`WeightedMainResultStatementAt`, `WeightedUnique.WeightedUGHalfStatementAt`) are phrased over it.

This file supplies the conjecture-level statements on that side:

* `BundledGame.toWeighted`: the uniform-weight embedding `BundledGame → WeightedBundledGame`,
  together with the fact that it preserves the alphabet size, the value of every assignment, and
  hence `Yes`, `No`, `IsDTo1` and `IsUniqueGame`;
* `WeightedUniqueGamesConjecture`, `WeightedDTo1Conjecture`: the conjectures over
  `WeightedBundledGame`;
* `uniqueGamesConjecture_iff_toWeighted`: the unweighted conjecture
  is *equivalent* to the weighted one restricted to uniform-weight targets, i.e. to targets in the
  image of `toWeighted`;
* `weightedUniqueGamesConjecture_of_uniqueGamesConjecture`: hence the unweighted conjecture
  implies the weighted one.

## Which way the implication goes

`toWeighted` is an *embedding of targets*, so
`UniqueGamesConjecture → WeightedUniqueGamesConjecture` (post-compose the reduction with
`toWeighted`).  The weighted conjecture is therefore formally the **weaker** of the two.

An exact value-preserving converse is not proved in this module. A weight cannot be
represented by repeated edges in `Finset (A × B)`, and a vertex blow-up lets copies of a
vertex receive different labels. Soundness therefore needs a bound uniform over those
copy-dependent assignments.

The separate theorem `UniqueGames.DKKMS.exists_bundledGame_of_weightedBundled`
provides an approximate transfer: completeness is preserved, while the NO threshold increases by
an arbitrary positive `η`. It uses the blow-up construction and the quasirandom set-system result
`UniqueGames.DKKMS.exists_quasirandomBlowup`.
This approximate theorem is distinct from exact preservation of the optimum. The results here
establish the forward conjecture implication and `uniqueGamesConjecture_iff_toWeighted`, the
equivalence restricted to uniform-weight targets.

## `GapReduces`

The definitions below are phrased with `UniqueGames.DKKMS.GapReduces` and therefore inherit its
defect: `UniqueGames.DKKMS.gapReduces_of_degenerate` proves that `GapReduces` is satisfied
by a degenerate map. `UniqueGames.DKKMS.Weighted.Encoding` states the corresponding forms with
polynomial-time reductions over `Complexity.FP`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-! ## Fibre counts

`Games.LabelCover.IsDTo1Constraint` counts a fibre with `Finset.card` of a filter, while
`UniqueGames.DKKMS.WeightedGame.IsDTo1` counts it with `Nat.card` of a subtype.  This is the
translation.
-/

/-- A fibre counted as a subtype is the fibre counted as a filtered `Finset`. -/
theorem natCard_fiber_eq_card_filter {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (b : β) :
    Nat.card {a : α // f a = b} = (Finset.univ.filter fun a => f a = b).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ## The uniform-weight embedding -/

/-- **A `BundledGame` as a `WeightedBundledGame`**, with uniform weights.  The edge index is
`Fin (nA * nB)` laid out along `finProdFinEquiv`, so an edge index *is* an endpoint pair and no
multiplicity is created; the weight of every edge is `1 / #edges`, which is precisely the law
`Games.LabelCover.value` averages against
(`UniqueGames.DKKMS.LabelCoverBridge.value_eq_wexp_uniform`). -/
def BundledGame.toWeighted (G : BundledGame) : WeightedBundledGame where
  nA := G.nA
  nB := G.nB
  sA := G.sA
  sB := G.sB
  nE := G.nA * G.nB
  game :=
    { edges := G.game.edges.map finProdFinEquiv.toEmbedding
      weight := fun _ => ((G.game.edges.card : ℝ))⁻¹
      left := fun e => (finProdFinEquiv.symm e).1
      right := fun e => (finProdFinEquiv.symm e).2
      accepts := fun e σ σ' => (σ, σ') ∈ G.game.constraint (finProdFinEquiv.symm e)
      weight_nonneg := fun _ _ => by positivity
      weight_total := by
        rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
        exact mul_inv_cancel₀
          (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 G.game.edges_nonempty)) }

namespace BundledGame

@[simp] theorem toWeighted_nA (G : BundledGame) : G.toWeighted.nA = G.nA := rfl
@[simp] theorem toWeighted_nB (G : BundledGame) : G.toWeighted.nB = G.nB := rfl
@[simp] theorem toWeighted_sA (G : BundledGame) : G.toWeighted.sA = G.sA := rfl
@[simp] theorem toWeighted_sB (G : BundledGame) : G.toWeighted.sB = G.sB := rfl

/-- An assignment, pushed forward.  The two assignment types have the same fields; only the
packaging differs. -/
def toWeightedAssignment (G : BundledGame) (c : Games.LabelCover.Assignment G.game) :
    G.toWeighted.game.Assignment where
  labelA := c.labelA
  labelB := c.labelB

/-- An assignment, pulled back. -/
def ofWeightedAssignment (G : BundledGame) (c : G.toWeighted.game.Assignment) :
    Games.LabelCover.Assignment G.game where
  labelA := c.labelA
  labelB := c.labelB

@[simp] theorem ofWeightedAssignment_toWeightedAssignment (G : BundledGame)
    (c : Games.LabelCover.Assignment G.game) :
    G.ofWeightedAssignment (G.toWeightedAssignment c) = c := rfl

@[simp] theorem toWeightedAssignment_ofWeightedAssignment (G : BundledGame)
    (c : G.toWeighted.game.Assignment) :
    G.toWeightedAssignment (G.ofWeightedAssignment c) = c := rfl

/-- The edge index `finProdFinEquiv p` of the weighted game is satisfied exactly when the edge `p`
of the unweighted one is. -/
theorem satisfies_toWeightedAssignment (G : BundledGame) (c : Games.LabelCover.Assignment G.game)
    (p : Fin G.nA × Fin G.nB) :
    G.toWeighted.game.Satisfies (G.toWeightedAssignment c) (finProdFinEquiv p)
      ↔ G.game.satisfies c p := by
  show ((c.labelA (finProdFinEquiv.symm (finProdFinEquiv p)).1,
      c.labelB (finProdFinEquiv.symm (finProdFinEquiv p)).2) ∈
      G.game.constraint (finProdFinEquiv.symm (finProdFinEquiv p))) ↔ _
  rw [Equiv.symm_apply_apply]
  exact Iff.rfl

/-- **The embedding preserves the value.** -/
theorem value_toWeightedAssignment (G : BundledGame) (c : Games.LabelCover.Assignment G.game) :
    G.toWeighted.game.value (G.toWeightedAssignment c) = G.game.value c := by
  classical
  rw [LabelCoverBridge.value_eq_wexp_uniform G.game c]
  show wexp (G.game.edges.map finProdFinEquiv.toEmbedding)
      (fun _ => ((G.game.edges.card : ℝ))⁻¹)
      (fun e => if G.toWeighted.game.Satisfies (G.toWeightedAssignment c) e then (1 : ℝ) else 0)
    = _
  rw [wexp, wexp, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Equiv.coe_toEmbedding]
  by_cases hs : G.game.satisfies c p
  · rw [ite_eq_left ((G.satisfies_toWeightedAssignment c p).2 hs), ite_eq_left hs]
  · rw [ite_eq_right (fun h => hs ((G.satisfies_toWeightedAssignment c p).1 h)), ite_eq_right hs]

theorem value_ofWeightedAssignment (G : BundledGame) (c : G.toWeighted.game.Assignment) :
    G.game.value (G.ofWeightedAssignment c) = G.toWeighted.game.value c := by
  have h := G.value_toWeightedAssignment (G.ofWeightedAssignment c)
  rw [toWeightedAssignment_ofWeightedAssignment] at h
  exact h.symm

/-! ### The gap predicates transfer -/

theorem toWeighted_yes (G : BundledGame) (t : ℝ) : G.toWeighted.Yes t ↔ G.Yes t := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨G.ofWeightedAssignment c, by rwa [G.value_ofWeightedAssignment c]⟩
  · rintro ⟨c, hc⟩
    exact ⟨G.toWeightedAssignment c, by rwa [G.value_toWeightedAssignment c]⟩

theorem toWeighted_no (G : BundledGame) (t : ℝ) : G.toWeighted.No t ↔ G.No t := by
  constructor
  · intro h c
    have := h (G.toWeightedAssignment c)
    rwa [G.value_toWeightedAssignment c] at this
  · intro h c
    have := h (G.ofWeightedAssignment c)
    rwa [G.value_ofWeightedAssignment c] at this

/-- The constraint of the weighted game at the edge index `finProdFinEquiv p` is the constraint of
the unweighted one at the edge `p`. -/
theorem toWeighted_accepts (G : BundledGame) (p : Fin G.nA × Fin G.nB)
    (σ : Fin G.sA) (σ' : Fin G.sB) :
    G.toWeighted.game.accepts (finProdFinEquiv p) σ σ' ↔ (σ, σ') ∈ G.game.constraint p := by
  have h : finProdFinEquiv.symm (finProdFinEquiv p) = p := Equiv.symm_apply_apply _ _
  show ((σ, σ') ∈ G.game.constraint (finProdFinEquiv.symm (finProdFinEquiv p))) ↔ _
  rw [h]

/-- **The embedding preserves the constraint degree.** -/
theorem toWeighted_isDTo1 (G : BundledGame) (d : ℕ) : G.toWeighted.IsDTo1 d ↔ G.IsDTo1 d := by
  constructor
  · intro h p hp
    obtain ⟨f, hf, hcard⟩ := h (finProdFinEquiv p) (Finset.mem_map.2 ⟨p, hp, rfl⟩)
    refine ⟨f, fun a b => ?_, fun b => ?_⟩
    · exact (G.toWeighted_accepts p a b).symm.trans (hf a b)
    · exact (natCard_fiber_eq_card_filter f b).symm.trans (hcard b)
  · intro h e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 he
    obtain ⟨f, hf, hcard⟩ := h p hp
    refine ⟨f, fun σ σ' => ?_, fun σ' => ?_⟩
    · exact (G.toWeighted_accepts p σ σ').trans (hf σ σ')
    · exact (natCard_fiber_eq_card_filter f σ').trans (hcard σ')

theorem toWeighted_isUniqueGame (G : BundledGame) :
    G.toWeighted.IsUniqueGame ↔ G.IsUniqueGame :=
  G.toWeighted_isDTo1 1

/-! ### The two Unique Games target predicates

The conjecture-level agreement below is assembled from these pointwise statements; they also
transfer any `BundledGame`-phrased result to the weighted side. -/

/-- The YES target of `UniqueGamesConjecture`, read along the uniform-weight embedding. -/
theorem toWeighted_uniqueYes (G : BundledGame) (sA : ℕ) (δ : ℝ) :
    (G.toWeighted.sA = sA ∧ G.toWeighted.IsUniqueGame ∧ G.toWeighted.Yes (1 - δ))
      ↔ (G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 - δ)) := by
  rw [toWeighted_sA, G.toWeighted_isUniqueGame, G.toWeighted_yes]

/-- The NO target of `UniqueGamesConjecture`, read along the uniform-weight embedding. -/
theorem toWeighted_uniqueNo (G : BundledGame) (sA : ℕ) (δ : ℝ) :
    (G.toWeighted.sA = sA ∧ G.toWeighted.IsUniqueGame ∧ G.toWeighted.No δ)
      ↔ (G.sA = sA ∧ G.IsUniqueGame ∧ G.No δ) := by
  rw [toWeighted_sA, G.toWeighted_isUniqueGame, G.toWeighted_no]

end BundledGame

/-! ## The conjectures over the weighted target -/

/-- **The Unique Games Conjecture, over the weighted target.**  For every `δ > 0` there is an
alphabet size `sA` such that the source gap problem `GapReduces` to distinguishing weighted Unique
Games with alphabet size `sA` and value `≥ 1 - δ` from those with value `≤ δ`.

This is `UniqueGames.DKKMS.UniqueGamesConjecture` with `BundledGame` replaced by
`WeightedBundledGame`, the target of the weighted statements
(`WeightedUnique.WeightedUGHalfStatementAt`, and the long-code test of
`UniqueGames.RichGames.LongCodeTest`). -/
def WeightedUniqueGamesConjecture {S : Type*} (srcYes srcNo : S → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
    GapReduces srcYes srcNo
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 - δ))
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No δ)

/-- **The `d`-to-`1` Conjecture, over the weighted target.**  For every `δ > 0` there is an
alphabet size `sA` such that the source gap problem `GapReduces` to distinguishing weighted
`d`-to-`1` games with alphabet size `sA` and value `1` from those with value `≤ δ`.
This is `UniqueGames.DKKMS.DTo1Conjecture` with `BundledGame` replaced by `WeightedBundledGame`. -/
def WeightedDTo1Conjecture {S : Type*} (srcYes srcNo : S → Prop) (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
    GapReduces srcYes srcNo
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsDTo1 d ∧ G.Yes 1)
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsDTo1 d ∧ G.No δ)

/-! ## Agreement with the unweighted form

The weighted conjecture, restricted to targets of uniform weight, *is* the unweighted conjecture.
"Restricted to targets of uniform weight" is spelled as "the target predicates, read along
`toWeighted`", which is the image of the embedding.
-/

/-- **The uniform-weight specialization of `WeightedUniqueGamesConjecture` agrees with
`UniqueGamesConjecture`.**

The right-hand side is `WeightedUniqueGamesConjecture`'s target predicates read along the
uniform-weight embedding; the theorem says they define the same promise problem as those of
`UniqueGamesConjecture`. -/
theorem uniqueGamesConjecture_iff_toWeighted {S : Type*} (srcYes srcNo : S → Prop) :
    UniqueGamesConjecture srcYes srcNo ↔
      ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
        GapReduces srcYes srcNo
          (fun G : BundledGame =>
            G.toWeighted.sA = sA ∧ G.toWeighted.IsUniqueGame ∧ G.toWeighted.Yes (1 - δ))
          (fun G : BundledGame =>
            G.toWeighted.sA = sA ∧ G.toWeighted.IsUniqueGame ∧ G.toWeighted.No δ) := by
  have hy : ∀ (δ : ℝ) (sA : ℕ) (G : BundledGame),
      (G.toWeighted.sA = sA ∧ G.toWeighted.IsUniqueGame ∧ G.toWeighted.Yes (1 - δ))
        ↔ (G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 - δ)) :=
    fun δ sA G => G.toWeighted_uniqueYes sA δ
  have hn : ∀ (δ : ℝ) (sA : ℕ) (G : BundledGame),
      (G.toWeighted.sA = sA ∧ G.toWeighted.IsUniqueGame ∧ G.toWeighted.No δ)
        ↔ (G.sA = sA ∧ G.IsUniqueGame ∧ G.No δ) :=
    fun δ sA G => G.toWeighted_uniqueNo sA δ
  constructor
  · intro h δ hδ
    obtain ⟨sA, f, hfy, hfn⟩ := h δ hδ
    exact ⟨sA, f, fun s hs => (hy δ sA (f s)).2 (hfy s hs),
      fun s hs => (hn δ sA (f s)).2 (hfn s hs)⟩
  · intro h δ hδ
    obtain ⟨sA, f, hfy, hfn⟩ := h δ hδ
    exact ⟨sA, f, fun s hs => (hy δ sA (f s)).1 (hfy s hs),
      fun s hs => (hn δ sA (f s)).1 (hfn s hs)⟩

/-- **The unweighted conjecture implies the weighted one**: post-compose the reduction with the
uniform-weight embedding.

An exact converse is not proved; see the module docstring. -/
theorem weightedUniqueGamesConjecture_of_uniqueGamesConjecture {S : Type*}
    {srcYes srcNo : S → Prop} (h : UniqueGamesConjecture srcYes srcNo) :
    WeightedUniqueGamesConjecture srcYes srcNo := by
  intro δ hδ
  obtain ⟨sA, f, hfy, hfn⟩ := h δ hδ
  refine ⟨sA, fun s => (f s).toWeighted, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hfy s hs
    exact ⟨h1, ((f s).toWeighted_isUniqueGame).2 h2, ((f s).toWeighted_yes _).2 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hfn s hs
    exact ⟨h1, ((f s).toWeighted_isUniqueGame).2 h2, ((f s).toWeighted_no _).2 h3⟩

/-- **The unweighted `d`-to-`1` conjecture implies the weighted one.** -/
theorem weightedDTo1Conjecture_of_dTo1Conjecture {S : Type*}
    {srcYes srcNo : S → Prop} {d : ℕ} (h : DTo1Conjecture srcYes srcNo d) :
    WeightedDTo1Conjecture srcYes srcNo d := by
  intro δ hδ
  obtain ⟨sA, f, hfy, hfn⟩ := h δ hδ
  refine ⟨sA, fun s => (f s).toWeighted, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hfy s hs
    exact ⟨h1, ((f s).toWeighted_isDTo1 d).2 h2, ((f s).toWeighted_yes _).2 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hfn s hs
    exact ⟨h1, ((f s).toWeighted_isDTo1 d).2 h2, ((f s).toWeighted_no _).2 h3⟩

end UniqueGames.DKKMS
