import UniqueGames.DKKMS.Reduction.Normalization
import UniqueGames.DKKMS.Weighted.Game

/-!
# The edge distribution as a single weighted sum (Section 4.2 of DKKMS)

`ThreeLin.graphExp` expresses the edge distribution of Section 4.2 of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games Conjecture?*, as an
*iterated* expectation: a uniform average over `𝒰`, around a `β`-weighted sum over restrictions,
around two uniform averages over zoom windows.  That shape is convenient for the analysis, but a
constraint graph (`WeightedGame`) needs one `Finset` of edges carrying one weight function.

This file flattens the four sampling steps into a single sum.  The edge index is

```
EdgeIndex = ((U : 𝒰) × (restriction of U)) × Gr(X,ℓ-1) × Gr(X,ℓ) ,
```

a `Finset.sigma` (because the restriction's type depends on `U`) crossed with the two
Grassmannians.  The last two components range over *everything*; the constraint that `L'` lies in
`Gr(X_V, ℓ-1)` and that `L` lies in `Gr(X_U,ℓ)` above `L'` is expressed by the weight, which is
`0` off the two zoom windows.  That is what makes the index a plain product and keeps
`Finset.sum_product` applicable.

The main results are

* `graphExp_eq_sum`: the flattening identity;
* `edgeWeight_nonneg` and `sum_edgeWeight`: the flat weight is a probability weight, which is
  `graphExp_const` read through the flattening;
* `edgeSupport` and `graphExp_eq_sum_support`: the same identity restricted to the support of
  the weight, the edge set of the unfolded game.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean Grassmann

/-! ## Two rewriting lemmas for uniform averages -/

/-- A uniform average is a weighted sum with constant weight `1/|s|`.  This holds on the empty set
too, both sides being `0`, which is why no nonemptiness hypothesis appears. -/
theorem avgOn_eq_sum_inv {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    Probability.avgOn s f = ∑ x ∈ s, ((s.card : ℝ))⁻¹ * f x := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc, Finset.card_eq_zero.1 hc]
    simp
  · rw [dite_eq_right hc, ← Finset.mul_sum, div_eq_inv_mul]

/-- Summing an indicator-weighted function over the whole type is summing over the indicated
set. -/
theorem sum_univ_ite_mem_mul {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (c : ℝ)
    (g : α → ℝ) :
    ∑ x : α, (if x ∈ s then c else 0) * g x = ∑ x ∈ s, c * g x := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun x _ hx => by rw [ite_eq_right hx, zero_mul])]
  exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {ell : ℕ}

/-! ## The two zoom windows, named -/

variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-- `V`, the variable set a restriction of `U` retains, as a function of the dependent choice
function `p` that indexes the `β`-weighted restriction step. -/
def restrVars (inst : ThreeLin ι E) (U : Finset E) (p : ∀ e ∈ U, Option ι) : Finset ι :=
  restrictVars inst U (toRestriction U p)

/-- The window of the third sampling step: `L' ∈ Gr(X_V, ℓ-1)`. -/
def zoomB (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) (p : ∀ e ∈ U, Option ι) :
    Finset (GrVertex (ell - 1) (Space ι)) :=
  zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p))

/-- The window of the last sampling step: the `L ∈ Gr(X_U, ℓ)` containing a given `L'`. -/
def zoomA (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) (Lp : GrVertex (ell - 1) (Space ι)) :
    Finset (GrVertex ell (Space ι)) :=
  zoom ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U)

open Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `subspaceExp` at a restriction, written through the two named windows.  Definitional, but
`subspaceExp` is declared under `open Classical in` and its equation lemmas do not rewrite, so
this is the usable form. -/
theorem subspaceExp_eq_zoom (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (g : GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ) :
    subspaceExp inst ell U (restrVars inst U p) g
      = Probability.avgOn (zoomB inst ell U p) fun Lp =>
          Probability.avgOn (zoomA inst ell U Lp) fun L => g L Lp :=
  rfl

/-! ## The flat edge index -/

/-- The flat index of an edge of `G_unfolded`: the tuple `U`, the restriction that produced `V`,
the right subspace `L'` and the left subspace `L`.

`U` and its restriction form a `Sigma` because the type of a restriction depends on `U`; `L'` and
`L` range over the full Grassmannians, with the nesting conditions expressed by the weight. -/
abbrev EdgeIndex (ι E : Type*) [DecidableEq ι] [DecidableEq E] (ell : ℕ) : Type _ :=
  ((U : Finset E) × (∀ e ∈ U, Option ι)) ×
    (GrVertex (ell - 1) (Space ι) × GrVertex ell (Space ι))

variable [Fintype E]

/-- The edges of the flattened graph: a legitimate tuple, a restriction of it, and any pair of
subspaces. -/
def edgeIndexSet (inst : ThreeLin ι E) (ell k : ℕ) : Finset (EdgeIndex ι E ell) :=
  ((legitTuples inst k).sigma fun U => restrictionFinset inst U) ×ˢ Finset.univ

open Boolean
open Classical in
/-- **The flat edge weight.**  The product of the masses of the four sampling steps: `1/|𝒰|` for
the tuple, the `β`-weight of the restriction, and `1/|window|` for each of the two uniform
subspace choices, with an indicator that vanishes on the pairs `(L', L)` the process cannot
produce. -/
def edgeWeight (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (x : EdgeIndex ι E ell) : ℝ :=
  ((legitTuples inst k).card : ℝ)⁻¹ * restrictionWeight inst β x.1.1 x.1.2 *
    ((if x.2.1 ∈ zoomB inst ell x.1.1 x.1.2 then
        ((zoomB inst ell x.1.1 x.1.2).card : ℝ)⁻¹ else 0) *
      (if x.2.2 ∈ zoomA inst ell x.1.1 x.2.1 then
        ((zoomA inst ell x.1.1 x.2.1).card : ℝ)⁻¹ else 0))

/-! ## The flattening identity -/

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The two subspace steps, flattened: summing the weight over all pairs `(L', L)` recovers
`subspaceExp`. -/
theorem sum_univ_edgeWeight_mul (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (U : Finset E)
    (p : ∀ e ∈ U, Option ι)
    (g : GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ) :
    ∑ x : GrVertex (ell - 1) (Space ι) × GrVertex ell (Space ι),
        edgeWeight inst β ell k (⟨U, p⟩, x) * g x.2 x.1
      = ((legitTuples inst k).card : ℝ)⁻¹ * restrictionWeight inst β U p *
          subspaceExp inst ell U (restrVars inst U p) g := by
  classical
  set c : ℝ := ((legitTuples inst k).card : ℝ)⁻¹ * restrictionWeight inst β U p with hc
  rw [Fintype.sum_prod_type]
  have hinner : ∀ Lp : GrVertex (ell - 1) (Space ι),
      ∑ L : GrVertex ell (Space ι), edgeWeight inst β ell k (⟨U, p⟩, (Lp, L)) * g L Lp
        = (if Lp ∈ zoomB inst ell U p then ((zoomB inst ell U p).card : ℝ)⁻¹ else 0) *
            (c * ∑ L ∈ zoomA inst ell U Lp, ((zoomA inst ell U Lp).card : ℝ)⁻¹ * g L Lp) := by
    intro Lp
    rw [← sum_univ_ite_mem_mul (zoomA inst ell U Lp) ((zoomA inst ell U Lp).card : ℝ)⁻¹
      (fun L => g L Lp), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [edgeWeight, ← hc]
    ring
  rw [Finset.sum_congr rfl fun Lp _ => hinner Lp,
    sum_univ_ite_mem_mul (zoomB inst ell U p) ((zoomB inst ell U p).card : ℝ)⁻¹
      (fun Lp => c * ∑ L ∈ zoomA inst ell U Lp, ((zoomA inst ell U Lp).card : ℝ)⁻¹ * g L Lp),
    subspaceExp, avgOn_eq_sum_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Lp _ => ?_
  rw [avgOn_eq_sum_inv]
  simp only [zoomB, zoomA]
  ring

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The flattening identity.**  `graphExp` is a single weighted sum over the flat edge index. -/
theorem graphExp_eq_sum (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ)
    (f : Finset E → GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ) :
    graphExp inst β ell k f
      = ∑ x ∈ edgeIndexSet inst ell k, edgeWeight inst β ell k x * f x.1.1 x.2.2 x.2.1 := by
  classical
  rw [edgeIndexSet, Finset.sum_product, Finset.sum_sigma]
  rw [graphExp, avgOn_eq_sum_inv]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [edgeExp, wexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [sum_univ_edgeWeight_mul inst β ell k U p (f U)]
  simp only [restrVars]
  ring

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The flattening identity for an integrand that reads the whole edge.**

`graphExp_eq_sum` assumes the integrand depends only on `(U, L, L')`.  The *value* of an
assignment does not: the `B`-side label reads `V`, which is determined by the restriction and is
not a function of `(U, L')`.  This is the same computation with the integrand allowed to see the
flat index; it is used to identify `unfoldedValue` with the paper's `E_U[p(U)]`
(`ThreeLin.unfoldedValue_eq_avgOn_pOfTuple`). -/
theorem sum_edgeIndexSet_eq_avgOn (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ)
    (F : EdgeIndex ι E ell → ℝ) :
    ∑ x ∈ edgeIndexSet inst ell k, edgeWeight inst β ell k x * F x
      = Probability.avgOn (legitTuples inst k) fun U =>
          wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
            subspaceExp inst ell U (restrVars inst U p) fun L Lp => F (⟨U, p⟩, (Lp, L)) := by
  classical
  rw [edgeIndexSet, Finset.sum_product, Finset.sum_sigma, avgOn_eq_sum_inv]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [wexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_univ_edgeWeight_mul inst β ell k U p fun L Lp => F (⟨U, p⟩, (Lp, L))]
  ring

/-! ## The flat weight is a probability weight -/

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem edgeWeight_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (k : ℕ)
    (x : EdgeIndex ι E ell) : 0 ≤ edgeWeight inst β ell k x := by
  classical
  refine mul_nonneg (mul_nonneg (by positivity)
    (restrictionWeight_nonneg h0 h1 _ _)) (mul_nonneg ?_ ?_) <;>
  · split
    · positivity
    · exact le_rfl

open Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- The flat weights sum to `1`: this is `graphExp_const` read through `graphExp_eq_sum`. -/
theorem sum_edgeWeight {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k : ℕ}
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) :
    ∑ x ∈ edgeIndexSet inst ell k, edgeWeight inst β ell k x = 1 := by
  classical
  have h := graphExp_eq_sum inst β ell k (fun _ _ _ => (1 : ℝ))
  rw [graphExp_const h0 h1 hne hell] at h
  simpa using h.symm

/-! ## The support of the edge weight

`edgeIndexSet` lists every pair `(L', L)`, most of which the sampling process cannot produce.
Those have weight `0`, so no expectation notices them, but a constraint graph does: a pair with
`L' ⊄ L` carries no meaningful constraint and would break the `2`-to-`1` count.  The unfolded game
is therefore built on the support `edgeSupport`.
-/

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- Off the two zoom windows the flat weight vanishes. -/
theorem edgeWeight_eq_zero_of_notMem {β : ℝ} {k : ℕ} {x : EdgeIndex ι E ell}
    (h : ¬ (x.2.1 ∈ zoomB inst ell x.1.1 x.1.2 ∧ x.2.2 ∈ zoomA inst ell x.1.1 x.2.1)) :
    edgeWeight inst β ell k x = 0 := by
  classical
  rw [edgeWeight]
  rcases not_and_or.1 h with h' | h'
  · rw [ite_eq_right h', zero_mul, mul_zero]
  · rw [ite_eq_right h', mul_zero, mul_zero]

open Boolean
open Classical in
/-- **The support of the edge distribution**: those flat indices whose two subspaces can be drawn
by the process, i.e. `L' ∈ Gr(X_V, ℓ-1)` and `L ∈ Gr(X_U, ℓ)` with `L' ⊆ L`. -/
def edgeSupport (inst : ThreeLin ι E) (ell k : ℕ) : Finset (EdgeIndex ι E ell) :=
  (edgeIndexSet inst ell k).filter fun x =>
    x.2.1 ∈ zoomB inst ell x.1.1 x.1.2 ∧ x.2.2 ∈ zoomA inst ell x.1.1 x.2.1

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem edgeSupport_subset (inst : ThreeLin ι E) (ell k : ℕ) :
    edgeSupport inst ell k ⊆ edgeIndexSet inst ell k :=
  Finset.filter_subset _ _

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On the support the right subspace lies inside the left one, as the constraint requires. -/
theorem le_of_mem_edgeSupport {k : ℕ} {x : EdgeIndex ι E ell}
    (hx : x ∈ edgeSupport (inst := inst) ell k) :
    (x.2.1 : Submodule F2 (Space ι)) ≤ (x.2.2 : Submodule F2 (Space ι)) := by
  classical
  rw [edgeSupport, Finset.mem_filter] at hx
  exact (mem_zoom.1 hx.2.2).1

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- Restricting a weighted sum to the support changes nothing. -/
theorem sum_edgeSupport {β : ℝ} {k : ℕ} (g : EdgeIndex ι E ell → ℝ) :
    ∑ x ∈ edgeSupport (inst := inst) ell k, edgeWeight inst β ell k x * g x
      = ∑ x ∈ edgeIndexSet inst ell k, edgeWeight inst β ell k x * g x := by
  classical
  refine Finset.sum_subset (edgeSupport_subset inst ell k) fun x hx hnot => ?_
  rw [edgeWeight_eq_zero_of_notMem ?_, zero_mul]
  intro hc
  exact hnot (by rw [edgeSupport, Finset.mem_filter]; exact ⟨hx, hc⟩)

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The flattening identity, on the support. -/
theorem graphExp_eq_sum_support (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ)
    (f : Finset E → GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ) :
    graphExp inst β ell k f
      = ∑ x ∈ edgeSupport inst ell k, edgeWeight inst β ell k x * f x.1.1 x.2.2 x.2.1 := by
  rw [sum_edgeSupport, graphExp_eq_sum]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The flat weights on the support still sum to `1`. -/
theorem sum_edgeWeight_support {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k : ℕ}
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) :
    ∑ x ∈ edgeSupport inst ell k, edgeWeight inst β ell k x = 1 := by
  classical
  have h := sum_edgeSupport (inst := inst) (ell := ell) (β := β) (k := k) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  exact sum_edgeWeight h0 h1 hne hell

end ThreeLin

end UniqueGames.DKKMS
