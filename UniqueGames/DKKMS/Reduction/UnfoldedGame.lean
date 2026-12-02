import UniqueGames.DKKMS.Reduction.FlatEdge
import UniqueGames.DKKMS.Completeness.GlobalStrategy
import UniqueGames.DKKMS.Reduction.BadEdge

/-!
# DKKMS Section 4.2: `G_unfolded` as a weighted constraint graph

> The instance `G_unfolded` is a bipartite constraint graph `G = (A, B, E, Π, Σ_A, Σ_B)` where
> `A = {(U,L) | U ∈ 𝒰, L ∈ Gr(X_U,ℓ), L ∩ H_U = {0}}`, `B = {(V,L') | V ∈ 𝒱, L' ∈ Gr(X_V,ℓ-1)}`,
> `Σ_A` is the set of linear functions on `L`, `Σ_B` the linear functions on `L'`, and the
> constraint accepts `(σ, σ')` iff `σ|_{L'} = σ'`.

This file realizes that graph as a `UniqueGames.DKKMS.WeightedGame`, using the flat edge index
`EdgeIndex`.  The value of an assignment is then an object one can prove completeness and soundness
statements about, and `value_eq_graphExp` says it *is* the paper's three-stage expectation of the
acceptance indicator.

## Two deviations from the paper

1. **The `A`-side condition `L ∩ H_U = {0}` is dropped here.**  The paper builds it into the
   vertex set `A`, but the edge distribution it writes down (Section 4.2, "the distribution over
   edges") does *not* condition on it: it draws `L' ∈ Gr(X_V,ℓ-1)` and then `L ⊇ L'` inside
   `Gr(X_U,ℓ)`, and nothing forbids `L ∩ H_U ≠ {0}`.  Such an `L` is not a vertex of the paper's
   `A`.  The condition holds for all but an exponentially small fraction of the draws (that is
   `badEdgeWeight_small` below), but
   "almost all" is not "all", so the paper's edge distribution must be read as implicitly
   *conditioned* (`ERRATA.md` E233).  Since the unfolded graph's constraint (`σ|_{L'} = σ'`) never
   mentions `H_U`, dropping the condition costs nothing here; only the folded graph needs it, and
   the folded game `foldedGame` is built on the edges satisfying it and renormalizes by the kept
   mass.

2. **`B` records `V` alongside `L'`.**  `V` is determined by the *restriction* drawn at stage 1,
   not by `(U, L')`, so `V` is part of the right endpoint, as in the paper.  The
   consequence is that the acceptance indicator of a general assignment is a function of the whole
   flat edge index and not of `(U, L, L')` alone; `value_eq_graphExp` therefore takes the
   integrand as an input together with a proof that it *is* the indicator on the support.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean Grassmann

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## Vertices and alphabets -/

/-- The `A` side, as the game sees it: a tuple of equations together with an `ℓ`-space.  The
paper's extra condition `L ∩ H_U = {0}` is discussed in the module docstring. -/
abbrev GameA (ι E : Type*) [DecidableEq ι] (ell : ℕ) : Type _ :=
  Finset E × GrVertex ell (Space ι)

/-- The `B` side: a set of variables together with an `(ℓ-1)`-space. -/
abbrev GameB (ι : Type*) [DecidableEq ι] (ell : ℕ) : Type _ :=
  Finset ι × GrVertex (ell - 1) (Space ι)

/-- `Σ_A`: the linear functions on the left vertex's subspace. -/
abbrev gameLA (ι E : Type*) [DecidableEq ι] (ell : ℕ) : GameA ι E ell → Type _ :=
  fun a => LocalFun ((a.2 : Submodule F2 (Space ι)))

/-- `Σ_B`: the linear functions on the right vertex's subspace. -/
abbrev gameLB (ι : Type*) [DecidableEq ι] (ell : ℕ) : GameB ι ell → Type _ :=
  fun b => LocalFun ((b.2 : Submodule F2 (Space ι)))

/-! ## The game -/

open Boolean
open Classical in
/-- **`G_unfolded`** as a weighted constraint graph.  The edges are the support of the flat edge
distribution, the weight is `edgeWeight`, and the constraint is the paper's `σ|_{L'} = σ'` — with
the containment `L' ⊆ L` packaged into the constraint as an existential, so that off the support
(where it fails) the constraint is unsatisfiable rather than meaningless. -/
def unfoldedGame (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) :
    WeightedGame (GameA ι E ell) (GameB ι ell) (EdgeIndex ι E ell)
      (gameLA ι E ell) (gameLB ι ell) where
  edges := edgeSupport inst ell k
  weight := edgeWeight inst β ell k
  left x := (x.1.1, x.2.2)
  right x := (restrVars inst x.1.1 x.1.2, x.2.1)
  accepts x σ σ' := ∃ h : (x.2.1 : Submodule F2 (Space ι)) ≤ (x.2.2 : Submodule F2 (Space ι)),
    resLE h σ = σ'
  weight_nonneg _ _ := edgeWeight_nonneg h0 h1 k _
  weight_total := sum_edgeWeight_support h0 h1 hne hell

variable {β : ℝ} {k : ℕ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
  {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k}

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
@[simp] theorem unfoldedGame_edges :
    (unfoldedGame inst β ell k h0 h1 hne hell).edges = edgeSupport inst ell k := rfl

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
@[simp] theorem unfoldedGame_weight :
    (unfoldedGame inst β ell k h0 h1 hne hell).weight = edgeWeight inst β ell k := rfl

/-! ## The value is the paper's expectation -/

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The value of an assignment is `graphExp` of the acceptance indicator.**  This links
`UniqueGames.DKKMS.WeightedGame.value` to the three-stage edge distribution of Section 4.2.

The integrand `f` is an input rather than being read off the assignment, because a general
assignment's acceptance indicator depends on the right endpoint's variable set `V`, which is a
function of the *restriction* drawn at stage 1 and not of `(U, L, L')`; see the module docstring.
The hypothesis says exactly that `f` computes the indicator on every edge that carries mass. -/
theorem value_eq_graphExp (c : (unfoldedGame inst β ell k h0 h1 hne hell).Assignment)
    (f : Finset E → GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ)
    (hf : ∀ x ∈ edgeSupport inst ell k,
      (if (unfoldedGame inst β ell k h0 h1 hne hell).Satisfies c x then (1 : ℝ) else 0)
        = f x.1.1 x.2.2 x.2.1) :
    (unfoldedGame inst β ell k h0 h1 hne hell).value c = graphExp inst β ell k f := by
  classical
  rw [WeightedGame.value, wexp, graphExp_eq_sum_support]
  exact Finset.sum_congr rfl fun x hx => by rw [unfoldedGame_weight, hf x hx]

/-! ## The constraints are `2`-to-`1` -/

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The constraints of `G_unfolded` are `2`-to-`1`.**  This is `Edge.card_accepts`
transported to the flat edge index: on the support
`L' ⊆ L` and the two dimensions differ by one, so restriction along the inclusion is
`2`-to-`1`. -/
theorem unfoldedGame_isDTo1 (hell1 : 1 ≤ ell) :
    (unfoldedGame inst β ell k h0 h1 hne hell).IsDTo1 2 := by
  classical
  intro x hx
  have hle : (x.2.1 : Submodule F2 (Space ι)) ≤ (x.2.2 : Submodule F2 (Space ι)) :=
    le_of_mem_edgeSupport (inst := inst) (k := k) hx
  have hdim : Module.finrank F2 (x.2.2 : Submodule F2 (Space ι))
      = Module.finrank F2 (x.2.1 : Submodule F2 (Space ι)) + 1 := by
    rw [x.2.2.2, x.2.1.2]
    omega
  refine ⟨resLE hle, ?_, card_fiber_resLE hle hdim⟩
  intro σ σ'
  constructor
  · rintro ⟨h, hσ⟩
    have hh : h = hle := Subsingleton.elim _ _
    subst h
    exact hσ
  · exact fun hσ => ⟨hle, hσ⟩

/-! ## Completeness for the unfolded graph -/

/-- The global strategy `⟪x, ·⟫`, read off on both sides. -/
def globalStrategy (x : Space ι) :
    (unfoldedGame inst β ell k h0 h1 hne hell).Assignment where
  labelA a := globalRes (dotFun x) (a.2 : Submodule F2 (Space ι))
  labelB b := globalRes (dotFun x) (b.2 : Submodule F2 (Space ι))

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Completeness for `G_unfolded`: the global strategy has value `1`, for *every* assignment
`x` to the `3`-Lin variables.**

That is not an oversight but the paper's own observation that `G_unfolded` "does not yet make
sense because it does not take into account the constraints imposed by the equations at all".
The equations enter only through folding. -/
theorem value_globalStrategy_eq_one (x : Space ι) :
    (unfoldedGame inst β ell k h0 h1 hne hell).value (globalStrategy x) = 1 := by
  classical
  refine WeightedGame.value_eq_one_of_forall _ fun ed hed => ?_
  refine ⟨le_of_mem_edgeSupport (inst := inst) (k := k) hed, ?_⟩
  exact resLE_globalRes _ _

/-! ## The `A`-side condition on the support

The folded graph collapses the `A` side along `FoldRel`, and its vertices are the classes
`𝒞(U,L)` (`FoldedVertex`).  Forming the class of a flat edge's left
endpoint means building an `AVertex`, and every field of `AVertex` is available from membership
in `edgeSupport` — legitimacy from `U ∈ 𝒰`, `dim L = ℓ` from `GrVertex`, `L ⊆ X_U` from
`L ∈ Zoom[L', X_U]` — *except* `L ∩ H_U = {0}`.  The edges where it fails are `badEdges`, and
`badEdgeWeight_small` bounds their mass.
-/

open Boolean
open Classical in
/-- The flat edges whose left endpoint fails the paper's `A`-side condition `L ∩ H_U = {0}`. -/
def badEdges (inst : ThreeLin ι E) (ell k : ℕ) : Finset (EdgeIndex ι E ell) :=
  (edgeSupport inst ell k).filter fun x =>
    ¬ ((x.2.2 : Submodule F2 (Space ι)) ⊓ inst.eqSpace x.1.1 = ⊥)


omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The bad edges are exactly the support of `badFun`, so their total weight is a
`graphExp`. -/
theorem sum_badEdges_eq_graphExp (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) :
    ∑ x ∈ badEdges inst ell k, edgeWeight inst β ell k x
      = graphExp inst β ell k (badFun inst ell) := by
  classical
  rw [graphExp_eq_sum_support, badEdges, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [badFun]
  split <;> simp

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- At `ℓ = 0` there is no bad event at all: the only `0`-dimensional space is `⊥`, which meets
nothing. -/
theorem graphExp_badFun_zero (inst : ThreeLin ι E) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (k : ℕ) :
    graphExp inst β 0 k (badFun inst 0) = 0 := by
  classical
  have hzero : ∀ (U : Finset E) (L : GrVertex 0 (Space ι)) (Lp : GrVertex (0 - 1) (Space ι)),
      badFun inst 0 U L Lp = 0 := by
    intro U L Lp
    have hbot : (L : Submodule F2 (Space ι)) = ⊥ := Submodule.finrank_eq_zero.1 L.2
    rw [badFun]
    simp [hbot]
  refine le_antisymm ?_
    (graphExp_nonneg h0 h1 0 k fun U L Lp => le_of_eq (hzero U L Lp).symm)
  rw [graphExp]
  refine avgOn_le_const le_rfl fun U _ => ?_
  rw [edgeExp]
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_le fun p _ => ?_
  rw [subspaceExp]
  refine avgOn_le_const le_rfl fun Lp _ => ?_
  exact avgOn_le_const le_rfl fun L _ => le_of_eq (hzero U L Lp)

open Classical in
/-- **The `A`-side condition holds for all but a vanishing fraction of the edge mass.**

For a legitimate `k`-tuple, `dim X_U = 3k` (`finrank_varSpace`) and `dim H_U = k`
(`finrank_eqSpace`), so an `ℓ`-space drawn inside `X_U` misses `H_U` except with probability
`O(2^{ℓ-k})`. The listed `A`-vertices require `L ∩ H_U = {0}`, whereas the sampling law
before conditioning can also produce spaces that fail this requirement. Restricting that law
to the listed vertices requires accounting for the discarded mass and renormalizing the
surviving distribution.

## Where the constant `2^{ℓ+2}/2^k` comes from

Write `m` for the number of equations of `U` that the restriction keeps whole, so that
`|V| = 3m + (k - m) = 2m + k` and — the equations of a legitimate tuple being variable-disjoint —
`dim (H_U ∩ X_V) = m` exactly.  Split the bad event by where the offending vector sits.

* `0 ≠ v ∈ L' ∩ H_U`.  Then `v ∈ H_U ∩ X_V`, and a union bound over its `2^m - 1` nonzero vectors
  against a uniform `L' ∈ Gr(X_V, ℓ-1)` gives
  `(2^m - 1)(2^{ℓ-1} - 1)/(2^{2m+k} - 1) ≤ 2^m · 2^{ℓ-2m-k} = 2^{ℓ-m-k} ≤ 2^{ℓ-k}`.
* `0 ≠ v ∈ (L ∩ H_U) \ L'`.  Then `L = L' + ⟨w⟩` with `w ∈ (H_U + L') \ L'`, at most `2^{k+ℓ-1}`
  choices out of `2^{3k} - 2^{ℓ-1} ≥ 2^{3k-1}` — probability at most `2^{ℓ-2k}`.

The sum is at most `3·2^{ℓ-k} ≤ 2^{ℓ+2}/2^k`, which is the bound stated.  At the boundary `ℓ = k`
the bound is `4`, and the total edge mass is `1` (`sum_edgeWeight_support`), so nothing is claimed
there; the content is for `ℓ ≪ k`, which is the paper's regime.

## Why the bound is explicit in `k`

An asymptotic form `∀ δ > 0, ∀ ℓ, ∃ k₀, ∀ k ≥ k₀, …` would be **vacuous** over the fixed finite
equation type `E`: taking `k₀ := |E| + 1` makes `legitTuples inst k` — a subset of
`Finset.powersetCard k Finset.univ` — empty for every `k ≥ k₀`, hence `edgeIndexSet`,
`edgeSupport` and `badEdges` empty and the sum `0`.  No asymptotic-in-`k` statement can have
content here, because `𝒰` is *empty* for large `k`; only an explicit bound valid at every `k`
does.  Hence the quantitative form below.

The proof gives the stronger constant `2^{ℓ+1}` (`graphExp_badFun_le`); the statement keeps
`2^{ℓ+2}`, which is all its uses need. -/
theorem badEdgeWeight_small (inst : ThreeLin ι E) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (ell k : ℕ) (hell : ell ≤ k) :
    ∑ x ∈ badEdges inst ell k, edgeWeight inst β ell k x ≤ (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
  classical
  have hstep : (2 : ℝ) ^ (ell + 1) / 2 ^ k ≤ (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans (le_of_eq (sum_badEdges_eq_graphExp inst β ell k)) (le_trans ?_ hstep)
  rcases Nat.eq_zero_or_pos ell with hz | hpos
  · subst hz
    rw [graphExp_badFun_zero inst h0 h1]
    positivity
  · exact graphExp_badFun_le h0 h1 hpos hell

end ThreeLin

end UniqueGames.DKKMS
