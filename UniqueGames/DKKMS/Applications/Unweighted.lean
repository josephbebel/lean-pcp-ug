import UniqueGames.DKKMS.Applications.Blowup
import UniqueGames.DKKMS.MainResult.Weighted
import UniqueGames.DKKMS.Applications.CorrUG

/-!
# From weighted games back to `BundledGame`

The main theorem of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1
Games Conjecture?* (Section 1.2), and its Unique Games corollary (Section 1.5) are proved for
weighted games: `weightedMainResult` (module `UniqueGames.DKKMS.MainResult.Weighted`) and
`WeightedUnique.weightedCorollaryUG` (module `UniqueGames.DKKMS.Applications.CorrUG`). The
statements in `UniqueGames.DKKMS.Statements` use `BundledGame`, whose value is a uniform average
over a finite set of edges. This module transfers the weighted results to that representation.

## Vertex deletion and padding

`WeightedBundledGame.AlmostPerfect δ` bounds the deleted set by edge mass.
`BundledGame.AlmostPerfect δ` instead bounds the number of deleted vertices by
`δ * (nA + nB)`. A mass bound does not imply that vertex-fraction bound.

For the latter definition, deleting all `A` vertices leaves no constraints. Thus
`BundledGame.almostPerfect_of_nA_le` reduces its deletion criterion to
`nA ≤ δ * (nA + nB)`. Adding isolated `B` vertices increases the denominator without changing
value or `IsDTo1`. `BundledGame.exists_padB_almostPerfect` supplies this value-preserving
padding for every positive `δ` and every game with an assignment. The vertex-deletion clause
therefore adds no restriction to near-perfect completeness under this representation.
The weighted deletion criterion is different: deleting the entire `A` side costs edge mass one.

## Simulating the edge distribution

A `Finset (A × B)` cannot hold parallel copies of the same edge. The blow-up construction
instead uses disjoint sets of copy pairs for distinct weighted edges, so each simulated edge
has one original constraint and inherits `IsDTo1` edge by edge.

Complete bipartite connections between copy classes would realize only rank-one weights
`w(a,b) ∝ K(a) * K(b)`. The weights `0.4, 0.1, 0.1, 0.4` on a four-cycle already violate
that restriction, as formalized by `rankOne_cross_eq` and `not_rankOne_fourCycle`.
The construction uses prescribed edge counts and quasirandom connections instead.

Soundness must account for assignments that label copies of one vertex differently.
Averaging the labels of copies gives a weighted assignment value governed by the full product
of the two copy classes, whereas the blow-up value uses only the selected copy pairs.
Mixing bounds compare these averages uniformly over labelings. For a projection constraint,
its acceptance matrix splits into rectangles indexed by the output label; summing the
rectangle errors controls the discrepancy. `UniqueGames.DKKMS.Applications.QuasirandomBlowup`
states the required uniform set-system comparison, and `UniqueGames.DKKMS.Applications.Blowup`
uses it to bound the soundness increase by `η`.

Degree counts alone do not give this uniform comparison. A subgraph of the form
`S × T ∪ Sᶜ × Tᶜ` can correlate with labels chosen from that partition. Likewise, a crude
comparison by inverse edge density would require a uniform bound on weight ratios, which the
β-biased edge distribution does not supply. The quasirandom comparison controls label-dependent
acceptance rather than merely reproducing edge counts.

## Transfer results and scope

`UniqueGames.DKKMS.exists_bundledGame_of_weightedBundled` gives an unweighted game with the same
completeness and `IsDTo1`, with additive `η` loss in soundness. It is
`Blowup.exists_bundledGame`, which combines weight rounding with
`UniqueGames.DKKMS.exists_quasirandomBlowup`.

`mainResultStatementAt_of_weighted` and `ugHalfStatementAt_of_weighted` combine that transfer
with padding. The corresponding `*_holds` theorems give the unweighted main theorem and
Unique Games corollary, and the hardness consequences from `Gap3LinHardness`.

These statement-level results use `GapReduces`, which imposes no computability requirement.
`gapReduces_of_degenerate` shows that choosing fixed YES and NO outputs according to the
source promise can satisfy that relation. The instance-level transfer here specifies the
weighted-game construction, but does not by itself establish a polynomial-time implementation;
that requirement is expressed separately by `GapReducesPoly`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace BundledGame

/-! ## Padding the `B` side with isolated vertices

`LabelCover` allows vertices that no edge touches.  They change `nB`, and therefore the
denominator of the vertex-fraction clause of `AlmostPerfect`, but they touch no edge and so
change neither `value` nor `IsDTo1`.
-/

/-- The inclusion of the old edge set into the padded one. -/
def padEmb (G : BundledGame) (m : ℕ) : (Fin G.nA × Fin G.nB) ↪ Fin G.nA × Fin (G.nB + m) where
  toFun e := (e.1, Fin.castAdd m e.2)
  inj' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.castAdd_injective _ _ h.2)

@[simp] theorem padEmb_apply (G : BundledGame) (m : ℕ) (e : Fin G.nA × Fin G.nB) :
    G.padEmb m e = (e.1, Fin.castAdd m e.2) := rfl

/-- **Pad the `B` side with `m` isolated vertices.**  The edges are the old ones, the constraint
at a padded vertex is empty (no edge reaches it). -/
@[reducible] def padB (G : BundledGame) (m : ℕ) : BundledGame where
  nA := G.nA
  nB := G.nB + m
  sA := G.sA
  sB := G.sB
  game :=
    { edges := G.game.edges.map (G.padEmb m)
      constraint := fun e =>
        if h : (e.2 : ℕ) < G.nB then G.game.constraint (e.1, ⟨(e.2 : ℕ), h⟩) else ∅
      edges_nonempty := G.game.edges_nonempty.map }

@[simp] theorem padB_nA (G : BundledGame) (m : ℕ) : (G.padB m).nA = G.nA := rfl

@[simp] theorem padB_nB (G : BundledGame) (m : ℕ) : (G.padB m).nB = G.nB + m := rfl

@[simp] theorem padB_sA (G : BundledGame) (m : ℕ) : (G.padB m).sA = G.sA := rfl

@[simp] theorem padB_edges (G : BundledGame) (m : ℕ) :
    (G.padB m).game.edges = G.game.edges.map (G.padEmb m) := rfl

/-- The constraint at an old edge is unchanged. -/
theorem padB_constraint_padEmb (G : BundledGame) (m : ℕ) (e : Fin G.nA × Fin G.nB) :
    (G.padB m).game.constraint (G.padEmb m e) = G.game.constraint e := by
  show (if h : ((Fin.castAdd m e.2 : Fin (G.nB + m)) : ℕ) < G.nB then
      G.game.constraint (e.1, ⟨((Fin.castAdd m e.2 : Fin (G.nB + m)) : ℕ), h⟩) else ∅)
    = G.game.constraint e
  exact dite_eq_left e.2.isLt

/-- An assignment of the padded game, restricted to the original vertices. -/
def restrictPadB (G : BundledGame) (m : ℕ) (c : Games.LabelCover.Assignment (G.padB m).game) :
    Games.LabelCover.Assignment G.game where
  labelA := c.labelA
  labelB b := c.labelB (Fin.castAdd m b)

/-- An assignment of the original game, extended by a default label on the padding. -/
def extendPadB (G : BundledGame) (m : ℕ) (d : Fin G.sB) (c : Games.LabelCover.Assignment G.game) :
    Games.LabelCover.Assignment (G.padB m).game where
  labelA := c.labelA
  labelB b := if h : (b : ℕ) < G.nB then c.labelB ⟨(b : ℕ), h⟩ else d

theorem restrictPadB_extendPadB (G : BundledGame) (m : ℕ) (d : Fin G.sB)
    (c : Games.LabelCover.Assignment G.game) :
    G.restrictPadB m (G.extendPadB m d c) = c := by
  cases c with
  | mk labelA labelB =>
    refine congrArg (Games.LabelCover.Assignment.mk labelA) ?_
    funext b
    show (if h : ((Fin.castAdd m b : Fin (G.nB + m)) : ℕ) < G.nB then
        labelB ⟨((Fin.castAdd m b : Fin (G.nB + m)) : ℕ), h⟩ else d) = labelB b
    exact dite_eq_left b.isLt

theorem satisfies_padB (G : BundledGame) (m : ℕ) (c : Games.LabelCover.Assignment (G.padB m).game)
    (e : Fin G.nA × Fin G.nB) :
    (G.padB m).game.satisfies c (G.padEmb m e) ↔ G.game.satisfies (G.restrictPadB m c) e := by
  rw [Games.LabelCover.satisfies, Games.LabelCover.satisfies, padB_constraint_padEmb]
  rfl

/-- **Padding preserves the value.** -/
theorem padB_value (G : BundledGame) (m : ℕ) (c : Games.LabelCover.Assignment (G.padB m).game) :
    (G.padB m).game.value c = G.game.value (G.restrictPadB m c) := by
  classical
  have hnum : (G.padB m).game.numSatisfied c = G.game.numSatisfied (G.restrictPadB m c) := by
    rw [Games.LabelCover.numSatisfied, Games.LabelCover.numSatisfied, padB_edges, Finset.filter_map,
      Finset.card_map]
    refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
    exact satisfies_padB G m c e
  rw [Games.LabelCover.value, Games.LabelCover.value, hnum, padB_edges, Finset.card_map]

theorem padB_no (G : BundledGame) (m : ℕ) {t : ℝ} (h : G.No t) : (G.padB m).No t := by
  intro c
  rw [padB_value]
  exact h _

theorem padB_yes (G : BundledGame) (m : ℕ) {t : ℝ} (h : G.Yes t) : (G.padB m).Yes t := by
  obtain ⟨c, hc⟩ := h
  refine ⟨G.extendPadB m (c.labelB G.game.edges_nonempty.choose.2) c, ?_⟩
  rw [padB_value, restrictPadB_extendPadB]
  exact hc

theorem padB_isDTo1 (G : BundledGame) (m : ℕ) {d : ℕ} (h : G.IsDTo1 d) : (G.padB m).IsDTo1 d := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.1 he
  rw [padB_constraint_padEmb]
  exact h e₀ he₀

/-! ## The unweighted `AlmostPerfect` clause is a statement about vertex counts only -/

/-- **Deleting all of `A` satisfies the surviving constraints vacuously.**  So the unweighted
`AlmostPerfect δ` clause holds as soon as the vertex counts permit it — it says nothing about the
coloring `c`, which may be any assignment at all. -/
theorem almostPerfect_of_nA_le (G : BundledGame) (c : Games.LabelCover.Assignment G.game) {δ : ℝ}
    (h : (G.nA : ℝ) ≤ δ * (G.nA + G.nB)) : G.AlmostPerfect δ := by
  classical
  refine ⟨c, Finset.univ, ∅, ?_, ?_⟩
  · simpa using h
  · intro e _ hA
    exact absurd (Finset.mem_univ e.1) hA

/-- Enough padding makes the vertex-count condition hold. -/
theorem exists_pad_card (nA nB : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, (nA : ℝ) ≤ δ * (nA + (nB + m)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((nA : ℝ) / δ)
  refine ⟨m, ?_⟩
  have h1 : (nA : ℝ) / δ < m := hm
  have h2 : (nA : ℝ) < δ * m := by
    rw [div_lt_iff₀ hδ] at h1
    linarith [h1]
  have h3 : (0 : ℝ) ≤ δ * (nA + nB) := by positivity
  have h4 : δ * ((nA : ℝ) + (nB + m)) = δ * (nA + nB) + δ * m := by ring
  linarith

/-- **The unweighted `AlmostPerfect` clause is vacuous.**  For every `BundledGame` admitting an
assignment and every `δ > 0`, the same game with isolated vertices added has the same values, the
same alphabet and the same constraint degree, and satisfies `AlmostPerfect δ`.

In this sense the vertex-fraction form of the paper's "moreover" clause carries no information:
it can be arranged after the fact, without looking at the coloring. -/
theorem exists_padB_almostPerfect (G : BundledGame) (c : Games.LabelCover.Assignment G.game) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ G' : BundledGame, G'.sA = G.sA ∧ (∀ d : ℕ, G.IsDTo1 d → G'.IsDTo1 d) ∧
      (∀ t : ℝ, G.Yes t → G'.Yes t) ∧ (∀ t : ℝ, G.No t → G'.No t) ∧ G'.AlmostPerfect δ := by
  obtain ⟨m, hm⟩ := exists_pad_card G.nA G.nB hδ
  refine ⟨G.padB m, rfl, fun d hd => G.padB_isDTo1 m hd, fun _ ht => G.padB_yes m ht,
    fun _ ht => G.padB_no m ht, ?_⟩
  exact almostPerfect_of_nA_le _
    (G.extendPadB m (c.labelB G.game.edges_nonempty.choose.2) c) (by simpa using hm)

end BundledGame

/-! ## The rank-one obstruction

Joining every copy to every copy expresses only rank-one weights, and the edge distribution of
the reduction is not rank one.  These two lemmas check that claim; this is why the blow-up of
`UniqueGames.DKKMS.Applications.Blowup` joins the copy classes by sparse quasirandom graphs rather
than complete bipartite ones.
-/

/-- **A complete-bipartite blow-up produces a rank-one weight array.**  If each vertex `x` is
replaced by `k x` copies and every copy of `a` is joined to every copy of `b`, the edge `(a,b)`
is simulated `k a * k b` times out of `N`, and any four such weights on a four-cycle satisfy the
determinant identity below.  Note there is no hypothesis: it holds for `N = 0` too. -/
theorem rankOne_cross_eq (p q r s N : ℝ) :
    (p * r / N) * (q * s / N) = (p * s / N) * (q * r / N) := by
  ring

/-- **The four-cycle with weights `2/5, 1/10, 1/10, 2/5` is not rank-one**, so no
complete-bipartite blow-up simulates it, with any copy counts and any number of edges.  The
two sides of `rankOne_cross_eq` would have to be `4/25` and `1/100`.

This is the instance behind the module docstring's claim that the copy classes must be joined by
a sparse graph whose *degree* carries the weight, not by the complete bipartite graph whose size
factors through the two endpoints. -/
theorem not_rankOne_fourCycle {p q r s N : ℝ} (h₁ : p * r / N = 2 / 5)
    (h₂ : p * s / N = 1 / 10) (h₃ : q * r / N = 1 / 10) (h₄ : q * s / N = 2 / 5) : False := by
  have key := rankOne_cross_eq p q r s N
  rw [h₁, h₂, h₃, h₄] at key
  norm_num at key

/-! ## The simulation theorem

The simulation theorem from `UniqueGames.DKKMS.Applications.Blowup`, used for the statement-level
transfers below.
-/

/-- **Unweighting.**  Every weighted bundled game is simulated by an unweighted
`BundledGame` over the same `A`-alphabet, with the same constraint degrees, *exactly* on the
completeness side and to within an additive `η` on the soundness side.

The construction (`Blowup.exists_bundledGame`) combines two results:

* `UniqueGames.DKKMS.exists_round_weights` approximates a probability weight in `ℓ¹` by integer
  multiplicities without losing mass on a prescribed set of edges. Taking that set to be
  the edges satisfied by an optimal assignment preserves completeness exactly, including
  the `Yes (1/2)` threshold required by `UGHalfStatementAt`.
* `UniqueGames.DKKMS.exists_quasirandomBlowup` constructs copy counts and prescribed-size sets of
  copy pairs, disjoint for parallel edges, with a uniform comparison over copy colorings.
  This comparison gives the soundness estimate for the simulated constraints.

For soundness, a single shared copy pair `(u,v)` defines a rounded assignment by reading
copy `u` at each left vertex and copy `v` at each right vertex. Averaging over these pairs
gives each edge the full-product marginal needed by the mixing comparison; independent
choices at every vertex are unnecessary for that expectation. -/
theorem exists_bundledGame_of_weightedBundled (W : WeightedBundledGame) {η : ℝ} (hη : 0 < η) :
    ∃ G : BundledGame, G.sA = W.sA ∧ (∀ d : ℕ, W.IsDTo1 d → G.IsDTo1 d) ∧
      (∀ t : ℝ, W.Yes t → G.Yes t) ∧ (∀ t : ℝ, W.No t → G.No (t + η)) :=
  Blowup.exists_bundledGame W hη

/-! ## The transfers -/

/-- The unweighted game simulating a weighted game: the simulation
`exists_bundledGame_of_weightedBundled`, then enough padding by isolated vertices to make the
vertex-fraction clause of `BundledGame.AlmostPerfect` hold. -/
def unweight (W : WeightedBundledGame) {η : ℝ} (hη : 0 < η) : BundledGame :=
  (exists_bundledGame_of_weightedBundled W hη).choose.padB
    (BundledGame.exists_pad_card (exists_bundledGame_of_weightedBundled W hη).choose.nA
      (exists_bundledGame_of_weightedBundled W hη).choose.nB hη).choose

variable {W : WeightedBundledGame} {η : ℝ}

theorem unweight_sA (hη : 0 < η) : (unweight W hη).sA = W.sA :=
  (exists_bundledGame_of_weightedBundled W hη).choose_spec.1

theorem unweight_isDTo1 (hη : 0 < η) {d : ℕ} (hd : W.IsDTo1 d) : (unweight W hη).IsDTo1 d :=
  BundledGame.padB_isDTo1 _ _ ((exists_bundledGame_of_weightedBundled W hη).choose_spec.2.1 d hd)

theorem unweight_yes (hη : 0 < η) {t : ℝ} (ht : W.Yes t) : (unweight W hη).Yes t :=
  BundledGame.padB_yes _ _ ((exists_bundledGame_of_weightedBundled W hη).choose_spec.2.2.1 t ht)

theorem unweight_no (hη : 0 < η) {t : ℝ} (ht : W.No t) : (unweight W hη).No (t + η) :=
  BundledGame.padB_no _ _ ((exists_bundledGame_of_weightedBundled W hη).choose_spec.2.2.2 t ht)

/-- The padding makes the `A`-side at most an `η`-fraction of the vertices. -/
theorem unweight_nA_le (hη : 0 < η) :
    ((unweight W hη).nA : ℝ) ≤ η * ((unweight W hη).nA + (unweight W hη).nB) := by
  have := (BundledGame.exists_pad_card (exists_bundledGame_of_weightedBundled W hη).choose.nA
    (exists_bundledGame_of_weightedBundled W hη).choose.nB hη).choose_spec
  simpa [unweight] using this

/-- The unweighted `AlmostPerfect δ` clause holds for `unweight W hη` when `η ≤ δ`, as soon as
there is any assignment at all. -/
theorem unweight_almostPerfect (hη : 0 < η) {δ : ℝ} (hηδ : η ≤ δ)
    (c : Games.LabelCover.Assignment (unweight W hη).game) : (unweight W hη).AlmostPerfect δ := by
  refine BundledGame.almostPerfect_of_nA_le _ c ((unweight_nA_le hη).trans ?_)
  have hpos : (0 : ℝ) ≤ (unweight W hη).nA + (unweight W hη).nB := by positivity
  exact mul_le_mul_of_nonneg_right hηδ hpos

/-- **The main theorem of DKKMS transfers from weighted games to `BundledGame`.**

The weighted statement is invoked at `δ/2` and `exists_bundledGame_of_weightedBundled` at `η = δ/2`:
the completeness side is exact and only needs `1 - δ ≤ 1 - δ/2`, while the soundness side uses
the other half of `δ` for the mixing error of the blow-up.  The `AlmostPerfect` clause of the
unweighted target is supplied by the padding, which is sound but, as the module docstring records,
also vacuous. -/
theorem mainResultStatementAt_of_weighted {s : ℝ} (h : WeightedMainResultStatementAt s) :
    MainResultStatementAt s := by
  intro δ hδ
  have hhalf : (0 : ℝ) < δ / 2 := by linarith
  obtain ⟨ε₀, hε₀, sA, f, hfy, hfn⟩ := h (δ / 2) hhalf
  refine ⟨ε₀, hε₀, sA, fun I => unweight (f I) hhalf, ?_, ?_⟩
  · rintro I hI
    obtain ⟨hsA, hd2, _, hy⟩ := hfy I hI
    have hy' : (unweight (f I) hhalf).Yes (1 - δ) := by
      obtain ⟨c, hc⟩ := unweight_yes hhalf hy
      exact ⟨c, by linarith⟩
    obtain ⟨c, _⟩ := id hy'
    exact ⟨(unweight_sA hhalf).trans hsA, unweight_isDTo1 hhalf hd2,
      unweight_almostPerfect hhalf (by linarith) c, hy'⟩
  · rintro I hI
    obtain ⟨hsA, hd2, hn⟩ := hfn I hI
    refine ⟨(unweight_sA hhalf).trans hsA, unweight_isDTo1 hhalf hd2, ?_⟩
    have hn' := unweight_no hhalf hn
    have heq : δ / 2 + δ / 2 = δ := by ring
    rwa [heq] at hn'

/-- **The Unique Games corollary of DKKMS transfers from weighted games to `BundledGame`.**
The Unique Games target has no `AlmostPerfect` clause, so no padding is needed, and the
completeness threshold `1/2` passes through unchanged because the completeness clause of
`exists_bundledGame_of_weightedBundled` is exact. -/
theorem ugHalfStatementAt_of_weighted {s : ℝ} (h : WeightedUnique.WeightedUGHalfStatementAt s) :
    UGHalfStatementAt s := by
  intro ε hε
  have hhalf : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨ε₀, hε₀, sA, f, hfy, hfn⟩ := h (ε / 2) hhalf
  refine ⟨ε₀, hε₀, sA, fun I => unweight (f I) hhalf, ?_, ?_⟩
  · rintro I hI
    obtain ⟨hsA, hu, hy⟩ := hfy I hI
    exact ⟨(unweight_sA hhalf).trans hsA, unweight_isDTo1 hhalf hu, unweight_yes hhalf hy⟩
  · rintro I hI
    obtain ⟨hsA, hu, hn⟩ := hfn I hI
    refine ⟨(unweight_sA hhalf).trans hsA, unweight_isDTo1 hhalf hu, ?_⟩
    have hn' := unweight_no hhalf hn
    have heq : ε / 2 + ε / 2 = ε := by ring
    rwa [heq] at hn'

/-! ## The unweighted statements, and their composition with Gap-3Lin hardness

The `BundledGame` forms of the statements in `UniqueGames.DKKMS.Statements`, obtained from the
weighted results by the transfers above, and their composition with the hardness of Gap-3Lin
(DKKMS Section 4.1).
-/

/-- **The main theorem of DKKMS, unweighted**, at every `Gap3Lin` soundness constant below `1`. -/
theorem mainResultStatementAt (s : ℝ) (hs1 : s < 1) : MainResultStatementAt s :=
  mainResultStatementAt_of_weighted (weightedMainResult s hs1)

/-- **The main theorem of DKKMS, unweighted**, for some `Gap3Lin` soundness constant in
`[1/2, 1)`. -/
theorem mainResultStatement_holds : MainResultStatement :=
  ⟨1 / 2, le_refl _, by norm_num, mainResultStatementAt _ (by norm_num)⟩

/-- **The Unique Games corollary of DKKMS, unweighted**, at every `Gap3Lin` soundness constant
below `1`. -/
theorem ugHalfStatementAt (s : ℝ) (hs1 : s < 1) : UGHalfStatementAt s :=
  ugHalfStatementAt_of_weighted (WeightedUnique.weightedCorollaryUG s hs1)

/-- **The Unique Games corollary of DKKMS, unweighted**, for some `Gap3Lin` soundness constant in
`[1/2, 1)`. -/
theorem ugHalfStatement_holds : UGHalfStatement :=
  ⟨1 / 2, le_refl _, by norm_num, ugHalfStatementAt _ (by norm_num)⟩

/-- **`2`-to-`1` hardness relative to the source problem, unweighted**, from Gap-3Lin hardness
(`Gap3LinHardness`) alone.

This is `UniqueGames.DKKMS.twoToOne_hardness_of_gap3lin` with its second hypothesis, the
`BundledGame` form of the main theorem, supplied by `mainResultStatementAt`. -/
theorem twoToOne_hardness_holds {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : Gap3LinHardness srcYes srcNo s) :
    ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
      GapReduces srcYes srcNo
        (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
        (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.No δ) :=
  twoToOne_hardness_of_gap3lin h3 (mainResultStatementAt s h3.1)

/-- **Unique Games hardness with completeness `1/2`, unweighted**, from Gap-3Lin hardness
(`Gap3LinHardness`) alone. -/
theorem uniqueGames_hardness_holds {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : Gap3LinHardness srcYes srcNo s) :
    ∀ ε : ℝ, 0 < ε → ∃ sA : ℕ,
      GapReduces srcYes srcNo
        (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
        (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε) :=
  uniqueGames_hardness_of_gap3lin h3 (ugHalfStatementAt s h3.1)

end UniqueGames.DKKMS
