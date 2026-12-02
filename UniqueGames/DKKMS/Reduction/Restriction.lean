import UniqueGames.DKKMS.Reduction.Graph

/-!
# Restricting a tuple of equations to a set of variables (Section 4.2 of DKKMS)

The edge distribution of Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof
of the 2-to-1 Games Conjecture?*, builds the right endpoint from the left one:

> Choose a `k`-tuple `U = (e₁, …, e_k) ∈ 𝒰` uniformly at random and then construct a `k`-tuple
> `V` such that independently for `1 ≤ i ≤ k`, the `i`-th element of `V` is the equation `e_i`
> with probability `1-β` and is a variable in the equation `e_i` with probability `β`.

This file formalizes the combinatorial half of that: a *restriction* (`Restriction`) records, for
each equation of `U`, whether the whole equation is kept or a single one of its variables is
singled out, and `restrictVars` is the resulting variable set `V`.  The `β`-biased choice itself
is the weighting `restrictionWeight` on these restrictions.

The main structural fact is `coordSpace_restrictVars_le`: `X_V ⊆ X_U`, which is what makes
`L' ∈ Gr(X_V, ℓ-1)` a candidate for `L' ⊆ L ∈ Gr(X_U, ℓ)`.  The counting bounds
`card_restrictVars_le` and `le_card_restrictVars` are the paper's "sets `V` of up to `3k`
variables", with the matching lower bound `k` coming from legitimacy.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## Restrictions -/

/-- A restriction of a tuple: for each equation, either keep it whole (`none`) or single out one
of its variables (`some i`). -/
abbrev Restriction (ι E : Type*) : Type _ := E → Option ι

/-- A restriction is *valid* for `U` when every singled-out variable belongs to its equation. -/
def ValidRestriction (inst : ThreeLin ι E) (U : Finset E) (c : Restriction ι E) : Prop :=
  ∀ e ∈ U, ∀ i, c e = some i → i ∈ inst.vars e

omit [Fintype ι] in
/-- The variables kept from a single equation. -/
def keptVars (inst : ThreeLin ι E) (c : Restriction ι E) (e : E) : Finset ι :=
  (c e).elim (inst.vars e) fun i => {i}

omit [Fintype ι] [DecidableEq E] in
@[simp] theorem keptVars_none {c : Restriction ι E} {e : E} (h : c e = none) :
    keptVars inst c e = inst.vars e := by
  rw [keptVars, h]
  rfl

omit [Fintype ι] [DecidableEq E] in
@[simp] theorem keptVars_some {c : Restriction ι E} {e : E} {i : ι} (h : c e = some i) :
    keptVars inst c e = {i} := by
  rw [keptVars, h]
  rfl

omit [Fintype ι] [DecidableEq E] in
/-- On a valid restriction the kept variables are variables of the equation. -/
theorem keptVars_subset {U : Finset E} {c : Restriction ι E} (hc : ValidRestriction inst U c)
    {e : E} (he : e ∈ U) : keptVars inst c e ⊆ inst.vars e := by
  classical
  rcases hcase : c e with _ | i
  · rw [keptVars_none hcase]
  · rw [keptVars_some hcase, Finset.singleton_subset_iff]
    exact hc e he i hcase

omit [Fintype ι] [DecidableEq E] in
theorem keptVars_nonempty {c : Restriction ι E} (e : E) : (keptVars inst c e).Nonempty := by
  classical
  rcases hcase : c e with _ | i
  · rw [keptVars_none hcase]
    exact inst.vars_nonempty e
  · rw [keptVars_some hcase]
    exact Finset.singleton_nonempty i

omit [Fintype ι] [DecidableEq E] in
theorem card_keptVars_le (c : Restriction ι E) (e : E) : (keptVars inst c e).card ≤ 3 := by
  classical
  rcases hcase : c e with _ | i
  · rw [keptVars_none hcase, inst.card_vars e]
  · rw [keptVars_some hcase, Finset.card_singleton]
    omega

omit [Fintype ι] in
/-- `V`, the variable set retained by a restriction of `U`. -/
def restrictVars (inst : ThreeLin ι E) (U : Finset E) (c : Restriction ι E) : Finset ι :=
  U.biUnion (keptVars inst c)

omit [Fintype ι] [DecidableEq E] in
theorem mem_restrictVars {U : Finset E} {c : Restriction ι E} {i : ι} :
    i ∈ restrictVars inst U c ↔ ∃ e ∈ U, i ∈ keptVars inst c e := by
  rw [restrictVars, Finset.mem_biUnion]

omit [Fintype ι] [DecidableEq E] in
/-- The variables of `V` are variables of `U`. -/
theorem restrictVars_subset {U : Finset E} {c : Restriction ι E}
    (hc : ValidRestriction inst U c) : restrictVars inst U c ⊆ U.biUnion inst.vars := by
  intro i hi
  obtain ⟨e, he, hie⟩ := mem_restrictVars.1 hi
  exact Finset.mem_biUnion.2 ⟨e, he, keptVars_subset hc he hie⟩

/-! ## The two coordinate subspaces -/

omit [Fintype ι] [DecidableEq E] in
/-- **`X_V ⊆ X_U`.**  This is what lets `L' ∈ Gr(X_V, ℓ-1)` sit inside an `L ∈ Gr(X_U, ℓ)`. -/
theorem coordSpace_restrictVars_le {U : Finset E} {c : Restriction ι E}
    (hc : ValidRestriction inst U c) :
    coordSpace (restrictVars inst U c) ≤ inst.varSpace U := by
  rw [inst.varSpace_eq_coordSpace U]
  intro v hv i hi
  exact (mem_coordSpace.1 hv) i fun hmem => hi (restrictVars_subset hc hmem)

/-! ## Counting: the paper's "sets of up to `3k` variables" -/

omit [Fintype ι] [DecidableEq E] in
/-- At most `3` variables survive from each equation, so `|V| ≤ 3|U|`. -/
theorem card_restrictVars_le (U : Finset E) (c : Restriction ι E) :
    (restrictVars inst U c).card ≤ 3 * U.card := by
  classical
  calc (restrictVars inst U c).card
      ≤ ∑ e ∈ U, (keptVars inst c e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ U, 3 := Finset.sum_le_sum fun e _ => card_keptVars_le c e
    _ = 3 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype ι] [DecidableEq E] in
/-- At least one variable survives from each equation, so for a legitimate tuple `|U| ≤ |V|`;
a legitimate tuple of `k` equations restricts to between `k` and `3k` variables. -/
theorem le_card_restrictVars {U : Finset E} {c : Restriction ι E}
    (hU : inst.Legit U) (hc : ValidRestriction inst U c) :
    U.card ≤ (restrictVars inst U c).card := by
  classical
  have hdisj : ∀ e ∈ U, ∀ f ∈ U, e ≠ f →
      Disjoint (keptVars inst c e) (keptVars inst c f) := by
    intro e he f hf hef
    exact Finset.disjoint_of_subset_left (keptVars_subset hc he)
      (Finset.disjoint_of_subset_right (keptVars_subset hc hf) (hU e he f hf hef))
  rw [restrictVars, Finset.card_biUnion hdisj]
  calc U.card = ∑ _e ∈ U, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ U, (keptVars inst c e).card :=
        Finset.sum_le_sum fun e _ => Finset.card_pos.2 (keptVars_nonempty e)

end ThreeLin

end UniqueGames.DKKMS
