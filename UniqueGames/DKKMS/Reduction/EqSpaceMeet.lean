import UniqueGames.DKKMS.Reduction.EqSpaceDim
import UniqueGames.DKKMS.Reduction.Restriction

/-!
# `H_U ∩ X_V` and the size of `V` (Section 4.2 of DKKMS)

The edge distribution of Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof
of the 2-to-1 Games Conjecture?*, draws `U ∈ 𝒰`, restricts it to a variable set `V`, and then
draws `L' ∈ Gr(X_V, ℓ-1)` and `L ⊇ L'` in `Gr(X_U, ℓ)`.  The paper's `A` side additionally asks
for `L ∩ H_U = {0}`, and the estimate that makes this generic needs two exact counts about the
restricted tuple.  Both are proved here.

Write `m` for the number of equations of `U` that the restriction keeps whole (`wholeSet`; the
paper leaves this count implicit).  Then, for a legitimate `U` and a valid restriction,

* `card_restrictVars_eq`: `|V| = 2m + |U|`.  Each whole equation contributes its `3` variables
  and each singled-out equation exactly `1`, and legitimacy makes the contributions disjoint, so
  `|V| = 3m + (k - m)`.
* `eqSpace_inf_coordSpace`: `H_U ∩ X_V = H_{U'}` where `U'` is the set of whole equations,
  hence `finrank_eqSpace_inf_coordSpace`: `dim (H_U ∩ X_V) = m`.

The second is the one with content.  The inclusion `⊇` is immediate; for `⊆` one writes
`v ∈ H_U` in the basis `{x_e}_{e ∈ U}`, available because `U` is legitimate
(`linearIndependent_eqVec`), and observes that a generator with nonzero coefficient forces its
whole variable set into `V`: legitimacy makes `v` equal to the coefficient `g_e` at every variable
of `e`, so a nonzero coefficient makes `v` nonzero on all three variables of `e`, and `v ∈ X_V`
then puts those three variables in `V`.  By `vars_subset_restrictVars_iff` that happens only for
a whole equation.

Together with `finrank_varSpace` (`dim X_U = 3k`) and `finrank_eqSpace` (`dim H_U = k`) these are
the four dimension counts behind `ThreeLin.badEdgeWeight_small`: the two proved here enter the
restricted-side estimate `ThreeLin.avgOn_zoomB_bad_le`, the other two `ThreeLin.avgOn_zoomA_bad_le`.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {U : Finset E} {c : Restriction ι E}

/-! ## The whole-kept equations -/

open Classical in
/-- The equations of `U` that the restriction keeps whole.  Its cardinality is the paper's `m`. -/
def wholeSet (U : Finset E) (c : Restriction ι E) : Finset E :=
  U.filter fun e => c e = none

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] in
open Classical in
theorem mem_wholeSet {e : E} : e ∈ wholeSet U c ↔ e ∈ U ∧ c e = none := by
  classical
  rw [wholeSet, Finset.mem_filter]

open Boolean
omit [DecidableEq ι] [Fintype ι] [DecidableEq E] in
open Classical in
theorem wholeSet_subset : wholeSet U c ⊆ U := Finset.filter_subset _ _

omit [Fintype ι] [DecidableEq E] in
/-- A subset of a legitimate tuple is legitimate. -/
theorem Legit.subset {W : Finset E} (hU : inst.Legit U) (hW : W ⊆ U) : inst.Legit W :=
  fun e he e' he' hne => hU e (hW he) e' (hW he') hne

/-! ## `|V| = 2m + k` -/

omit [Fintype ι] [DecidableEq E] in
/-- The kept variables of an equation number `3` if it is kept whole and `1` otherwise. -/
theorem card_keptVars_eq (inst : ThreeLin ι E) (c : Restriction ι E) (e : E) :
    (keptVars inst c e).card = if c e = none then 3 else 1 := by
  classical
  rcases hcase : c e with _ | i
  · rw [keptVars_none hcase, inst.card_vars e]
    simp
  · rw [keptVars_some hcase, Finset.card_singleton]
    simp

omit [Fintype ι] [DecidableEq E] in
/-- **`|V| = 2m + |U|`.**  The kept variable sets are pairwise disjoint (legitimacy), whole
equations contribute `3` and singled-out ones `1`, so `|V| = 3m + (|U| - m)`. -/
theorem card_restrictVars_eq (hU : inst.Legit U) (hc : ValidRestriction inst U c) :
    (restrictVars inst U c).card = 2 * (wholeSet U c).card + U.card := by
  classical
  have hdisj : ∀ e ∈ U, ∀ f ∈ U, e ≠ f →
      Disjoint (keptVars inst c e) (keptVars inst c f) := fun e he f hf hef =>
    Finset.disjoint_of_subset_left (keptVars_subset hc he)
      (Finset.disjoint_of_subset_right (keptVars_subset hc hf) (hU e he f hf hef))
  rw [restrictVars, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun e _ => card_keptVars_eq inst c e,
    ← Finset.sum_filter_add_sum_filter_not U (fun e => c e = none)]
  have h1 : ∑ e ∈ U.filter (fun e => c e = none), (if c e = none then 3 else 1)
      = 3 * (wholeSet U c).card := by
    rw [Finset.sum_congr rfl fun e he => ite_eq_left (Finset.mem_filter.1 he).2, Finset.sum_const,
      smul_eq_mul, mul_comm, wholeSet]
  have h2 : ∑ e ∈ U.filter (fun e => ¬ c e = none), (if c e = none then 3 else 1)
      = (U.filter fun e => ¬ c e = none).card := by
    rw [Finset.sum_congr rfl fun e he => ite_eq_right (Finset.mem_filter.1 he).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  have h3 := Finset.card_filter_add_card_filter_not (s := U) (p := fun e => c e = none)
  rw [h1, h2, wholeSet] at *
  omega

/-! ## `vars e ⊆ V` characterizes the whole-kept equations -/

omit [Fintype ι] in
/-- **An equation's variables survive the restriction exactly when the equation is kept whole.**

The forward direction is where legitimacy enters: if `e` is singled out at `j`, then any other
variable `i` of `e` can only enter `V` through some equation `f ∈ U` with `i ∈ vars f`, and
disjointness forces `f = e`, hence `i = j`.  Since `|vars e| = 3 > 1`, such an `i ≠ j` exists. -/
theorem vars_subset_restrictVars_iff (hU : inst.Legit U) (hc : ValidRestriction inst U c)
    {e : E} (he : e ∈ U) :
    inst.vars e ⊆ restrictVars inst U c ↔ c e = none := by
  classical
  constructor
  · intro hsub
    rcases hcase : c e with _ | j
    · rfl
    · exfalso
      have hcard : 1 < (inst.vars e).card := by rw [inst.card_vars e]; norm_num
      obtain ⟨i, hi, hij⟩ := Finset.exists_mem_ne hcard j
      obtain ⟨f, hf, hif⟩ := mem_restrictVars.1 (hsub hi)
      have hife : i ∈ inst.vars f := keptVars_subset hc hf hif
      have hfe : f = e := by
        by_contra hne
        exact (Finset.disjoint_left.1 (hU f hf e he hne)) hife hi
      subst hfe
      rw [keptVars_some hcase, Finset.mem_singleton] at hif
      exact hij hif
  · intro hnone i hi
    exact mem_restrictVars.2 ⟨e, he, by rw [keptVars_none hnone]; exact hi⟩

/-! ## `H_U ∩ X_V = H_{U'}` -/

omit [Fintype ι] in
/-- The `⊇` half: the whole-kept generators lie in both `H_U` and `X_V`. -/
theorem eqSpace_wholeSet_le (hU : inst.Legit U) (hc : ValidRestriction inst U c) :
    inst.eqSpace (wholeSet U c)
      ≤ inst.eqSpace U ⊓ coordSpace (restrictVars inst U c) := by
  classical
  rw [eqSpace, Submodule.span_le]
  rintro _ ⟨e, he, rfl⟩
  have he' := mem_wholeSet.1 he
  refine Submodule.mem_inf.2 ⟨inst.eqVec_mem_eqSpace he'.1, mem_coordSpace.2 fun i hi => ?_⟩
  have : i ∉ inst.vars e := fun hc' =>
    hi ((vars_subset_restrictVars_iff hU hc he'.1).2 he'.2 hc')
  simp [eqVec_apply, this]

omit [Fintype ι] [DecidableEq E] in
/-- Reading a coefficient off a combination of the `x_e`: on a legitimate tuple the value of
`∑ g_e x_e` at any variable of `e` is `g_e`. -/
theorem sum_eqVec_apply (hU : inst.Legit U) (g : U → F2) {e : U} {i : ι}
    (hi : i ∈ inst.vars (e : E)) :
    (∑ e' : U, g e' • inst.eqVec (e' : E)) i = g e := by
  classical
  rw [Finset.sum_apply, Finset.sum_eq_single e]
  · simp [Pi.smul_apply, smul_eq_mul, eqVec_apply, hi]
  · intro e' _ hne
    have hnot : i ∉ inst.vars (e' : E) :=
      notMem_vars_of_ne hU e.2 e'.2 (fun h => hne (Subtype.ext h)) hi
    simp [Pi.smul_apply, smul_eq_mul, eqVec_apply, hnot]
  · intro hcon
    exact absurd (Finset.mem_univ e) hcon

open Boolean
omit [Fintype ι] in
open Classical in
/-- **`H_U ∩ X_V = H_{U'}`**, where `U'` is the set of equations the restriction keeps whole.

This is the identity the `A`-side estimate of Section 4.2 rests on: intersecting the equation
space with the restricted coordinate space throws away the singled-out equations. -/
theorem eqSpace_inf_coordSpace (hU : inst.Legit U) (hc : ValidRestriction inst U c) :
    inst.eqSpace U ⊓ coordSpace (restrictVars inst U c) = inst.eqSpace (wholeSet U c) := by
  classical
  refine le_antisymm ?_ (eqSpace_wholeSet_le hU hc)
  intro v hv
  obtain ⟨hvU, hvV⟩ := Submodule.mem_inf.1 hv
  rw [eqSpace_eq_span_range] at hvU
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hvU
  -- the coefficient function, extended by zero outside `U`
  set G : E → F2 := fun e => if h : e ∈ U then g ⟨e, h⟩ else 0 with hG
  have hGmem : ∀ e : U, G (e : E) = g e := by
    intro e
    rw [hG]
    simp
  -- a used generator forces its variables into `V`, hence is kept whole
  have hused : ∀ e ∈ U, G e ≠ 0 → e ∈ wholeSet U c := by
    intro e he hne
    refine mem_wholeSet.2 ⟨he, (vars_subset_restrictVars_iff hU hc he).1 fun i hi => ?_⟩
    by_contra hiV
    have hvi : v i = 0 := mem_coordSpace.1 hvV i hiV
    have : v i = G e := by
      rw [← hg, hGmem ⟨e, he⟩]
      exact sum_eqVec_apply hU g (e := ⟨e, he⟩) hi
    exact hne (this.symm.trans hvi)
  -- rewrite the combination as a sum over `U`, then over the whole-kept part
  have hsum : v = ∑ e ∈ U, G e • inst.eqVec e := by
    rw [← hg, ← Finset.sum_coe_sort U fun e => G e • inst.eqVec e]
    exact Finset.sum_congr rfl fun e _ => by rw [hGmem e]
  have hrestrict : ∑ e ∈ U, G e • inst.eqVec e
      = ∑ e ∈ wholeSet U c, G e • inst.eqVec e := by
    refine (Finset.sum_subset wholeSet_subset fun e he hnot => ?_).symm
    have : G e = 0 := by
      by_contra hne
      exact hnot (hused e he hne)
    rw [this, zero_smul]
  rw [hsum, hrestrict]
  exact Submodule.sum_mem _ fun e he =>
    Submodule.smul_mem _ _ (inst.eqVec_mem_eqSpace he)

omit [Fintype ι] in
/-- **`dim (H_U ∩ X_V) = m`**, the number of equations the restriction keeps whole, for a
legitimate `U` and a valid restriction. -/
theorem finrank_eqSpace_inf_coordSpace (hU : inst.Legit U) (hc : ValidRestriction inst U c) :
    Module.finrank F2 ↥(inst.eqSpace U ⊓ coordSpace (restrictVars inst U c))
      = (wholeSet U c).card := by
  classical
  rw [eqSpace_inf_coordSpace hU hc]
  exact finrank_eqSpace (hU.subset wholeSet_subset)

end ThreeLin

end UniqueGames.DKKMS
