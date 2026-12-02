import UniqueGames.DKKMS.Reduction.Normalization
import UniqueGames.DKKMS.Completeness.GlobalStrategy

/-!
# DKKMS Section 5.1: the counting half of the completeness lemma

From Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*:

> **Lemma (Completeness).**  Suppose there is an assignment for the variables of the `3`-Lin
> instance satisfying a `1-ε` fraction of the equations.  Then there is an assignment to at least
> a `1-kε` fraction of the vertices in `G_folded` such that all constraints induced on these
> vertices are satisfied.

The module `UniqueGames.DKKMS.Completeness.GlobalStrategy` proves the *semantic* half: on a tuple
`U` all of whose equations the assignment `x` satisfies, the induced global strategy `⟪x, ·⟫`
passes the constraint, folded or not (`unfoldFull_globalRes`, `foldedEdge_accepts_globalRes`).
This file proves the *counting* half: how often a random edge's tuple is entirely satisfied.

## The bound we prove, and how it relates to the paper's `1-kε`

The paper's argument is a union bound over the `k` coordinates of `U`, using that each coordinate
is a uniformly random equation.  Once `𝒰` is realized as a *set* of legitimate `k`-sets
(`legitTuples`, module `UniqueGames.DKKMS.Reduction.Vertices`) the marginal of a uniform `U ∈ 𝒰`
at a single coordinate is no longer exactly uniform on `E` (legitimacy biases it), so the sharp
statement is a union bound weighted by the **tuple degrees**

```
deg(e) = #{ U ∈ 𝒰 : e ∈ U } ,
```

giving

```
Pr[ some equation of U is unsatisfied ]  ≤  (Σ_{e ∈ Eq'} deg e) / |𝒰| .
```

This is exactly the paper's `kε` whenever the degrees are equal: `sum_tupleDeg` shows
`Σ_{e ∈ E} deg e = k·|𝒰|`, so an equal degree is `k·|𝒰|/|E|`, and the bound becomes
`|Eq'| · k / |E| = kε`.  `completeness_fraction_of_degree_le` records the version with an
explicit degree bound.  Degrees are *not* exactly equal for a general instance (this is the
same `O(k²/|X|)` slack the paper absorbs when it drops the illegitimate tuples), so the
statement keeps the degree sum rather than `kε`.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

/-! ## The average of an indicator -/

/-- A uniform average of a `{0,1}`-indicator is the density of the event.  On the empty set both
sides are `0`, so no nonemptiness hypothesis is needed. -/
theorem avgOn_indicator {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    Probability.avgOn s (fun x => if P x then (1 : ℝ) else 0)
      = ((s.filter P).card : ℝ) / (s.card : ℝ) := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]
    rw [Finset.card_eq_zero.1 hc]
    simp
  · rw [dite_eq_right hc, Finset.sum_boole]

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell : ℕ}

/-! ## Events that depend only on the tuple -/

/-- **An event depending only on `U` has probability equal to its density in `𝒰`.**  The two inner
stages integrate a constant, so they contribute nothing. -/
theorem graphExp_setIndicator [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k : ℕ} (hell : ell ≤ k) (S : Finset (Finset E)) :
    graphExp inst β ell k (fun U _ _ => if U ∈ S then (1 : ℝ) else 0)
      = (((legitTuples inst k) ∩ S).card : ℝ) / ((legitTuples inst k).card : ℝ) := by
  classical
  rw [graphExp, avgOn_congr _ (fun U hU => edgeExp_const h0 h1 hU hell _), avgOn_indicator,
    Finset.filter_mem_eq_inter]

/-! ## Tuple degrees -/

open Classical in
/-- `deg(e)`, the number of legitimate `k`-tuples using a given equation. -/
def tupleDeg (inst : ThreeLin ι E) (k : ℕ) (e : E) : ℕ :=
  ((legitTuples inst k).filter fun U => e ∈ U).card

open Classical in
omit [Fintype ι] in
/-- **The degree sum.**  Double counting the incidences between equations and legitimate tuples:
each of the `|𝒰|` tuples uses exactly `k` equations. -/
theorem sum_tupleDeg (k : ℕ) :
    ∑ e : E, tupleDeg inst k e = k * (legitTuples inst k).card := by
  classical
  have h : ∀ e : E, tupleDeg inst k e
      = ∑ U ∈ legitTuples inst k, if e ∈ U then 1 else 0 := fun e => Finset.card_filter _ _
  calc ∑ e : E, tupleDeg inst k e
      = ∑ e : E, ∑ U ∈ legitTuples inst k, if e ∈ U then 1 else 0 :=
        Finset.sum_congr rfl fun e _ => h e
    _ = ∑ U ∈ legitTuples inst k, ∑ e : E, if e ∈ U then 1 else 0 := Finset.sum_comm
    _ = ∑ U ∈ legitTuples inst k, U.card := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_boole]
        simp
    _ = ∑ _U ∈ legitTuples inst k, k :=
        Finset.sum_congr rfl fun U hU => card_of_mem_legitTuples hU
    _ = k * (legitTuples inst k).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
omit [Fintype ι] in
/-- **The union bound.**  The tuples meeting a set `B` of equations number at most the sum of the
degrees of `B`'s equations. -/
theorem card_filter_meets_le (B : Finset E) (k : ℕ) :
    ((legitTuples inst k).filter fun U => ∃ e ∈ B, e ∈ U).card
      ≤ ∑ e ∈ B, tupleDeg inst k e := by
  classical
  have hsub : ((legitTuples inst k).filter fun U => ∃ e ∈ B, e ∈ U)
      ⊆ B.biUnion fun e => (legitTuples inst k).filter fun U => e ∈ U := by
    intro U hU
    rw [Finset.mem_filter] at hU
    obtain ⟨e, heB, heU⟩ := hU.2
    exact Finset.mem_biUnion.2 ⟨e, heB, Finset.mem_filter.2 ⟨hU.1, heU⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-! ## The unsatisfied equations, and the satisfied tuples -/

open Classical in
/-- `Eq'`, the equations the assignment `x` fails. -/
def unsatEqs (inst : ThreeLin ι E) (x : Space ι) : Finset E :=
  Finset.univ.filter fun e => ¬ inst.Satisfies x e

omit [DecidableEq E] in
open Classical in
@[simp] theorem mem_unsatEqs {x : Space ι} {e : E} :
    e ∈ unsatEqs inst x ↔ ¬ inst.Satisfies x e := by
  rw [unsatEqs, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- The legitimate tuples all of whose equations `x` satisfies: the tuples on which the global
strategy `⟪x, ·⟫` passes (`edge_accepts_globalRes`). -/
def satTuples (inst : ThreeLin ι E) (x : Space ι) (k : ℕ) : Finset (Finset E) :=
  (legitTuples inst k).filter fun U => ∀ e ∈ U, inst.Satisfies x e

open Classical in
@[simp] theorem mem_satTuples {x : Space ι} {k : ℕ} {U : Finset E} :
    U ∈ satTuples inst x k ↔ U ∈ legitTuples inst k ∧ ∀ e ∈ U, inst.Satisfies x e :=
  Finset.mem_filter

open Classical in
/-- The complement of `satTuples` inside `𝒰` is exactly the set of tuples meeting `Eq'`. -/
theorem filter_not_sat (x : Space ι) (k : ℕ) :
    ((legitTuples inst k).filter fun U => ¬ ∀ e ∈ U, inst.Satisfies x e)
      = (legitTuples inst k).filter fun U => ∃ e ∈ unsatEqs inst x, e ∈ U := by
  classical
  refine Finset.filter_congr fun U _ => ?_
  constructor
  · intro h
    obtain ⟨e, heU, hne⟩ := by simpa using h
    exact ⟨e, mem_unsatEqs.2 hne, heU⟩
  · rintro ⟨e, he, heU⟩ hall
    exact (mem_unsatEqs.1 he) (hall e heU)

/-! ## The counting statement -/

open Boolean
open Classical in
/-- **The tuple-level union bound.**  All but a `(Σ_{e ∈ Eq'} deg e)/|𝒰|` fraction of the
legitimate tuples have every equation satisfied. -/
theorem card_legitTuples_le_card_satTuples_add (x : Space ι) (k : ℕ) :
    (legitTuples inst k).card
      ≤ (satTuples inst x k).card + ∑ e ∈ unsatEqs inst x, tupleDeg inst k e := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := legitTuples inst k) (p := fun U => ∀ e ∈ U, inst.Satisfies x e)
  have hbad : ((legitTuples inst k).filter fun U => ¬ ∀ e ∈ U, inst.Satisfies x e).card
      ≤ ∑ e ∈ unsatEqs inst x, tupleDeg inst k e := by
    rw [filter_not_sat]
    exact card_filter_meets_le _ k
  rw [satTuples]
  omega

variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Classical in
/-- **DKKMS Lemma (Completeness), counting half.**  For `β ∈ [0, 1]`, `ℓ ≤ k` and a nonempty
set of legitimate tuples, a random edge of `G_unfolded` has its tuple `U` entirely satisfied by
`x` with probability at least `1 - (Σ_{e ∈ Eq'} deg e)/|𝒰|`.

Combined with the module `UniqueGames.DKKMS.Completeness.GlobalStrategy`, where the induced
global strategy `⟪x, ·⟫` is shown to pass every constraint at such a `U`, both unfolded
(`edge_accepts_globalRes`) and folded (`foldedEdge_accepts_globalRes`), this is the completeness
lemma. -/
theorem completeness_fraction {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k : ℕ} (hell : ell ≤ k)
    (hne : (legitTuples inst k).Nonempty) (x : Space ι) :
    1 - (∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ)) / ((legitTuples inst k).card : ℝ)
      ≤ graphExp inst β ell k (fun U _ _ => if U ∈ satTuples inst x k then (1 : ℝ) else 0) := by
  classical
  have hNpos : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hne
  have hinter : (legitTuples inst k) ∩ satTuples inst x k = satTuples inst x k :=
    Finset.inter_eq_right.2 (Finset.filter_subset _ _)
  rw [graphExp_setIndicator h0 h1 hell, hinter]
  have hcast : ((legitTuples inst k).card : ℝ)
      ≤ ((satTuples inst x k).card : ℝ)
        + ((∑ e ∈ unsatEqs inst x, tupleDeg inst k e : ℕ) : ℝ) := by
    exact_mod_cast card_legitTuples_le_card_satTuples_add (inst := inst) x k
  push_cast at hcast
  have hrw : (1 : ℝ) - (∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ))
        / ((legitTuples inst k).card : ℝ)
      = (((legitTuples inst k).card : ℝ) - ∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ))
        / ((legitTuples inst k).card : ℝ) := by
    field_simp
  rw [hrw]
  exact div_le_div_of_nonneg_right (by linarith) hNpos.le

open Classical in
/-- The same bound with an explicit degree bound `deg e ≤ D`: the satisfied-tuple probability is
at least `1 - |Eq'| · D / |𝒰|`.  This is the shape the paper uses: with all degrees equal to `D`,
`sum_tupleDeg` forces `D = k|𝒰|/|E|` and the loss becomes `|Eq'| · k/|E| = kε`. -/
theorem completeness_fraction_of_degree_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k D : ℕ}
    (hell : ell ≤ k) (hne : (legitTuples inst k).Nonempty) (x : Space ι)
    (hD : ∀ e, tupleDeg inst k e ≤ D) :
    1 - ((unsatEqs inst x).card * D : ℝ) / ((legitTuples inst k).card : ℝ)
      ≤ graphExp inst β ell k (fun U _ _ => if U ∈ satTuples inst x k then (1 : ℝ) else 0) := by
  classical
  refine le_trans ?_ (completeness_fraction h0 h1 hell hne x)
  have hNpos : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hne
  have hsum : (∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ))
      ≤ ((unsatEqs inst x).card * D : ℝ) := by
    calc (∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ))
        ≤ ∑ _e ∈ unsatEqs inst x, (D : ℝ) :=
          Finset.sum_le_sum fun e _ => by exact_mod_cast hD e
      _ = ((unsatEqs inst x).card * D : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  linarith [div_le_div_of_nonneg_right hsum hNpos.le]

end ThreeLin

end UniqueGames.DKKMS
