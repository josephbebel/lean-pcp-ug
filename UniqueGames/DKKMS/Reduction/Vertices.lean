import UniqueGames.DKKMS.Reduction.EdgeDist

/-!
# DKKMS Section 4.2: the vertex sets `𝒰` and `𝒱`, and the outer uniform average

> Let `𝒰` be the set of all `k`-tuples of equations `U = (e₁, …, e_k)` from the regular
> `Gap3Lin` instance that are "legitimate", namely such that (a) the equations `e₁, …, e_k` are
> distinct and do not share variables and (b) for any pair of variables `x ∈ e_i` and `y ∈ e_j`,
> `i ≠ j`, `x, y` do not appear together in any equation in the instance.
> … Similarly, let `𝒱` be the collection of all sets `V` of up to `3k` variables.

`edgeExp` is the edge distribution rooted at a fixed `U`.  The outer stage — "choose a
`k`-tuple `U ∈ 𝒰` uniformly at random" — needs `𝒰` to exist as a finite object, which needs `E`
itself to be finite.  This file provides it:

* `legitTuples` stores the underlying equation sets of the paper's ordered `𝒰`, carved out of
  `Finset.powersetCard k Finset.univ` by the two legitimacy conditions
  `ThreeLin.Legit` and `ThreeLin.LegitB`. `UniqueGames.KMS.Block.OrderedTuples` restores the
  ordered tags and proves that their uniform `k!` multiplicity preserves the game-coloring
  predicate;
* `varSets` is `𝒱`, the variable sets of size at most `3k`; `restrictVars_mem_varSets` says the
  edge distribution never leaves it;
* `graphExp` is the full three-stage expectation, `Probability.avgOn 𝒰` wrapped around `edgeExp`.

We also record `finrank_varSpace`: on a legitimate tuple the equations are variable-disjoint, so
`dim X_U = 3k` exactly.  Together with `dim X_V = |V| ≥ k` this is what makes both zoom windows
of stage 2 nonempty (`zoom_coordSpace_nonempty`, `zoom_varSpace_nonempty`).
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]

/-! ## `𝒰`, the legitimate `k`-tuples -/

section Legit

variable [Fintype E]

open Classical in
/-- **`𝒰`.**  The legitimate `k`-tuples of equations: `k` distinct equations, pairwise
variable-disjoint (condition (a), `Legit`), and with no two variables from different equations
of the tuple occurring together in any equation of the instance (condition (b), `LegitB`).

The paper writes `U` as an ordered tuple. This finite index stores its equation set; the ordered
tags are restored when modeling the disjoint-union game, and their effect on colorability is
handled in `UniqueGames.KMS.Block.OrderedTuples`. -/
def legitTuples (inst : ThreeLin ι E) (k : ℕ) : Finset (Finset E) :=
  (Finset.univ.powersetCard k).filter fun U => inst.Legit U ∧ inst.LegitB U

omit [Fintype ι] [DecidableEq E] in
open Classical in
@[simp] theorem mem_legitTuples {inst : ThreeLin ι E} {k : ℕ} {U : Finset E} :
    U ∈ legitTuples inst k ↔ U.card = k ∧ inst.Legit U ∧ inst.LegitB U := by
  rw [legitTuples, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.1⟩, h.2⟩⟩

omit [Fintype ι] [DecidableEq E] in
theorem card_of_mem_legitTuples {inst : ThreeLin ι E} {k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) : U.card = k :=
  (mem_legitTuples.1 hU).1

omit [Fintype ι] [DecidableEq E] in
theorem legit_of_mem_legitTuples {inst : ThreeLin ι E} {k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) : inst.Legit U :=
  (mem_legitTuples.1 hU).2.1

omit [Fintype ι] [DecidableEq E] in
theorem legitB_of_mem_legitTuples {inst : ThreeLin ι E} {k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) : inst.LegitB U :=
  (mem_legitTuples.1 hU).2.2

end Legit

/-! ## `𝒱`, the variable sets of size at most `3k` -/

open Classical in
/-- **`𝒱`.**  The collection of all sets of at most `3k` variables. -/
def varSets (ι : Type*) [DecidableEq ι] [Fintype ι] (k : ℕ) : Finset (Finset ι) :=
  Finset.univ.filter fun V => V.card ≤ 3 * k

open Boolean
open Classical in
@[simp] theorem mem_varSets {k : ℕ} {V : Finset ι} :
    V ∈ varSets ι k ↔ V.card ≤ 3 * k := by
  rw [varSets, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

variable {inst : ThreeLin ι E}

omit [DecidableEq E] in
/-- **The edge distribution stays inside `𝒱`.**  Whatever restriction is drawn at stage 1, the
resulting variable set is one of the paper's "sets of up to `3k` variables". -/
theorem restrictVars_mem_varSets {k : ℕ} {U : Finset E} (hU : U.card = k)
    (c : Restriction ι E) : restrictVars inst U c ∈ varSets ι k := by
  classical
  rw [mem_varSets]
  simpa [hU] using card_restrictVars_le (inst := inst) U c

/-! ## The dimension of `X_U` -/

omit [Fintype ι] [DecidableEq E] in
/-- On a legitimate tuple the equations are variable-disjoint, so they contribute `3` variables
each. -/
theorem card_biUnion_vars {U : Finset E} (hU : inst.Legit U) :
    (U.biUnion inst.vars).card = 3 * U.card := by
  classical
  rw [Finset.card_biUnion fun e he f hf hef => hU e he f hf hef]
  calc ∑ e ∈ U, (inst.vars e).card = ∑ _e ∈ U, 3 := Finset.sum_congr rfl fun e _ => inst.card_vars e
    _ = 3 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype ι] [DecidableEq E] in
/-- **`dim X_U = 3k`** for a legitimate `k`-tuple `U`. -/
theorem finrank_varSpace {U : Finset E} (hU : inst.Legit U) :
    Module.finrank F2 (inst.varSpace U) = 3 * U.card := by
  classical
  rw [inst.varSpace_eq_coordSpace U, finrank_coordSpace, card_biUnion_vars hU]

/-! ## The outer uniform stage -/

variable [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Boolean Grassmann
open Classical in
/-- **The full edge distribution of `G_unfolded`.**  Stage 1's uniform half — "choose a `k`-tuple
`U ∈ 𝒰` uniformly at random" — wrapped around `edgeExp`, which supplies the `β`-biased half of
stage 1 and the two uniform subspace choices of stage 2.

The integrand is allowed to depend on `U` as well as on the two subspaces, because that is what
the completeness counting needs: the event "`U` contains no unsatisfied equation" is a function
of `U` alone. -/
def graphExp (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ)
    (f : Finset E → GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ) : ℝ :=
  Probability.avgOn (legitTuples inst k) fun U => edgeExp inst β ell U (f U)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Nonnegativity, inherited from all three stages. -/
theorem graphExp_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (ell k : ℕ)
    {f : Finset E → GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ}
    (hf : ∀ U L Lp, 0 ≤ f U L Lp) : 0 ≤ graphExp inst β ell k f := by
  classical
  exact Probability.avgOn_nonneg_of_nonneg _ _ fun U _ => edgeExp_nonneg h0 h1 ell U (hf U)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Monotonicity in the integrand, inherited from all three stages. -/
theorem graphExp_le_graphExp {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (ell k : ℕ)
    {f g : Finset E → GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ}
    (hfg : ∀ U L Lp, f U L Lp ≤ g U L Lp) :
    graphExp inst β ell k f ≤ graphExp inst β ell k g := by
  classical
  exact avgOn_le_avgOn _ fun U _ => edgeExp_le_edgeExp h0 h1 ell U (hfg U)

end ThreeLin

end UniqueGames.DKKMS
