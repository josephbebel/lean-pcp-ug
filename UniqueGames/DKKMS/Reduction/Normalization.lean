import UniqueGames.DKKMS.Reduction.Vertices

/-!
# DKKMS Section 4.2: the edge distribution is a probability distribution

`edgeExp` and `graphExp` express the paper's three-stage random process as an iterated
expectation.  Before any counting argument can be run one has to know that it is an expectation,
i.e. that it sends the constant `1` to `1`.  Two of the three stages are uniform averages over
`Finset`s, and `Probability.avgOn` returns `0` on the empty set, so this is the statement that both
zoom windows of stage 2 are nonempty:

* `Gr(X_V, ℓ-1)` is nonempty because `dim X_V = |V| ≥ |U| = k ≥ ℓ` (`finrank_coordSpace` plus
  `le_card_restrictVars`);
* the `L ∈ Gr(X_U, ℓ)` containing a given `L'` form a nonempty set because
  `L' ⊆ X_V ⊆ X_U` and `dim X_U = 3k ≥ ℓ` (`finrank_varSpace` plus `coordSpace_restrictVars_le`).

Both are instances of `zoom_nonempty`.

## The invalid restrictions

`restrictionFinset` indexes stage 1 by all dependent choice functions `∀ e ∈ U, Option ι`,
including those that single out a variable not belonging to its equation. Those choices carry
weight `0` (`stepWeight` is `0` off the equation), so they are harmless, but they are not
`ValidRestriction`s, and for them `X_V ⊆ X_U` fails.  So instead of arguing pointwise on
`restrictionFinset` we argue pointwise on the support, via
`validRestriction_of_restrictionWeight_ne_zero` and `wexp_congr_of_ne_zero`.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Grassmann Boolean

/-! ## Two averaging lemmas -/

/-- A uniform average of a constant is that constant, on a *nonempty* set.  The nonemptiness
hypothesis is not removable: `Probability.avgOn ∅ f = 0`. -/
theorem avgOn_const {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    Probability.avgOn s (fun _ => c) = c := by
  classical
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  unfold Probability.avgOn
  rw [dite_eq_right (Finset.card_ne_zero.mpr hs), Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Uniform averages only see the integrand on the set averaged over. -/
theorem avgOn_congr {α : Type*} [DecidableEq α] (s : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : Probability.avgOn s f = Probability.avgOn s g := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc, dite_eq_left hc]
  · rw [dite_eq_right hc, dite_eq_right hc, Finset.sum_congr rfl h]

/-- Two integrands that agree wherever the weight is nonzero have the same weighted sum. -/
theorem wexp_congr_of_ne_zero {α : Type*} (s : Finset α) (w f g : α → ℝ)
    (h : ∀ x ∈ s, w x ≠ 0 → f x = g x) : wexp s w f = wexp s w g := by
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hw : w x = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [h x hx hw]

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {ell : ℕ}

/-! ## Only valid restrictions carry weight -/

omit [Fintype ι] in
/-- **The invalid restrictions have weight zero.**  If some coordinate of `p` singles out a
variable outside its own equation, `stepWeight` kills that factor and hence the whole product. -/
theorem validRestriction_of_restrictionWeight_ne_zero {β : ℝ} {U : Finset E}
    {p : ∀ e ∈ U, Option ι} (h : restrictionWeight inst β U p ≠ 0) :
    inst.ValidRestriction U (toRestriction U p) := by
  classical
  intro e he i hi
  by_contra hni
  refine h (Finset.prod_eq_zero (Finset.mem_attach U ⟨e, he⟩) ?_)
  rw [toRestriction_mem he] at hi
  rw [hi, stepWeight_some, ite_eq_right hni]

/-! ## The two zoom windows of stage 2 are nonempty -/

variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Fintype (Space ι)] in
/-- **Stage 2a is nonempty.**  `Gr(X_V, m)` has a member as soon as `m ≤ |V|`, because
`dim X_V = |V|`.  Stage 2a is the case `m = ℓ-1`; the general `m` is used again by the covering
property of Section 4.4. -/
theorem zoom_coordSpace_nonempty {m : ℕ} {V : Finset ι} (hV : m ≤ V.card) :
    (zoom m (⊥ : Submodule F2 (Space ι)) (coordSpace V)).Nonempty := by
  refine zoom_nonempty bot_le (by simp) ?_
  rw [finrank_coordSpace]
  exact hV

omit [DecidableEq E] [Fintype (Space ι)] in
/-- **Stage 2b is nonempty.**  The `L ∈ Gr(X_U, ℓ)` containing a given `L' ⊆ X_U` exist as soon
as `ℓ ≤ dim X_U`; the dimension of `L'` is `ℓ-1 ≤ ℓ`, so the lower constraint is automatic. -/
theorem zoom_varSpace_nonempty {U : Finset E} {Lp : GrVertex (ell - 1) (Space ι)}
    (hle : (Lp : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hU : ell ≤ Module.finrank F2 (inst.varSpace U)) :
    (zoom ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U)).Nonempty :=
  zoom_nonempty hle (by rw [Lp.2]; exact Nat.sub_le _ _) hU

/-! ## The composite is a probability distribution -/

omit [DecidableEq E] [Fintype (Space ι)] in
/-- **Stage 2 preserves constants.**  Both uniform stages are averages over nonempty sets, so the
composite sends `c` to `c`. -/
theorem subspaceExp_const {U : Finset E} {V : Finset ι}
    (hVU : coordSpace (ι := ι) V ≤ inst.varSpace U)
    (hV : ell - 1 ≤ V.card) (hU : ell ≤ Module.finrank F2 (inst.varSpace U)) (c : ℝ) :
    subspaceExp inst ell U V (fun _ _ => c) = c := by
  classical
  have hinner : ∀ Lp ∈ zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (coordSpace (ι := ι) V),
      Probability.avgOn (zoom ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U)) (fun _ => c) = c := by
    intro Lp hLp
    exact avgOn_const (zoom_varSpace_nonempty ((mem_zoom.1 hLp).2.trans hVU) hU) c
  rw [subspaceExp, avgOn_congr _ hinner, avgOn_const (zoom_coordSpace_nonempty (m := ell - 1) hV)]

/-! ## The whole distribution -/

variable [Fintype E]

omit [Fintype (Space ι)] in
/-- **`edgeExp` is a probability distribution.**  For a legitimate `k`-tuple `U` and `ℓ ≤ k` the
edge distribution rooted at `U` sends constants to themselves.

Legitimacy enters twice: it gives `dim X_U = 3k` (so stage 2b has room), and it gives
`|V| ≥ |U| = k` (so stage 2a has room). -/
theorem edgeExp_const {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hell : ell ≤ k) (c : ℝ) :
    edgeExp inst β ell U (fun _ _ => c) = c := by
  classical
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hdim : ell ≤ Module.finrank F2 (inst.varSpace U) := by
    rw [finrank_varSpace hlegit, hcard]; omega
  rw [edgeExp, wexp_congr_of_ne_zero _ _ _ (fun _ => c) ?_]
  · exact (isProbWeight_restrictionWeight h0 h1 U).wexp_const c
  · intro p _ hw
    have hvalid : inst.ValidRestriction U (toRestriction U p) :=
      validRestriction_of_restrictionWeight_ne_zero hw
    refine subspaceExp_const (coordSpace_restrictVars_le hvalid) ?_ hdim c
    have := le_card_restrictVars hlegit hvalid
    omega

omit [Fintype (Space ι)] in
/-- **`graphExp` is a probability distribution**, provided the source instance has a legitimate
`k`-tuple.  The nonemptiness of `𝒰` is a property of the source instance — the paper gets it from
regularity, which makes all but an `O(k²/|X|)` fraction of `k`-tuples legitimate — so it is taken
as a hypothesis here. -/
theorem graphExp_const {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k : ℕ}
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (c : ℝ) :
    graphExp inst β ell k (fun _ _ _ => c) = c := by
  classical
  rw [graphExp, avgOn_congr _ (fun U hU => edgeExp_const h0 h1 hU hell c), avgOn_const hne]

end ThreeLin

end UniqueGames.DKKMS
