import UniqueGames.DKKMS.Reduction.Unfolding

/-!
# Regularity of the source instance, and separation of a pair of tuples (Section 4.2 of DKKMS)

The reduction of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games
Conjecture?*, starts from a *regular* `3`-Lin instance: every equation has three distinct
variables, every variable occurs in a constant number of equations, and two distinct equations
share at most one variable.  The tuples `U ∈ 𝒰` are moreover *legitimate*, which the paper
spells out as two conditions:

* (a) the equations of `U` are distinct and share no variables (`ThreeLin.Legit`);
* (b) for any pair of variables `x ∈ e_i` and `y ∈ e_j` with `i ≠ j`, the variables `x, y` do not
  appear together in any equation of the instance (`ThreeLin.LegitB`).

This file records (b) and the sharing bound (`ThreeLin.PairwiseThin`), and uses them to prove
`separated_union`: the union of two legitimate tuples is separated, i.e. every equation of
`U₁ ∪ U₂` owns a variable no other equation of the union uses.

That is the hypothesis `Separated (U₁ ∪ U₂)` of `ThreeLin.unfoldAt_agree`, so the unfolding claim
of Section 4.2 (two unfoldings of one class assignment agree on common subspaces) follows from
conditions on the source instance alone (`unfoldAt_agree_of_regular`).  The mechanism is the one
the paper sketches when it says the equations "can be reordered so that for all `i ≠ j`,
`e_i ∩ e'_j = ∅`": condition (b) forces at most one equation of the other tuple to meet a given
equation at all, and the sharing bound then costs that equation at most one of its three
variables.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]

namespace ThreeLin
open Grassmann

variable (inst : ThreeLin ι E)

/-! ## Regularity -/

/-- Two distinct equations of the instance share at most one variable. -/
def PairwiseThin : Prop :=
  ∀ e e' : E, e ≠ e' → (inst.vars e ∩ inst.vars e').card ≤ 1

/-- **Legitimacy condition (b).**  No two variables coming from different equations of `U` occur
together in an equation of the instance. -/
def LegitB (U : Finset E) : Prop :=
  ∀ e ∈ U, ∀ e' ∈ U, e ≠ e' → ∀ x ∈ inst.vars e, ∀ y ∈ inst.vars e', ∀ f : E,
    x ∈ inst.vars f → y ∈ inst.vars f → False

/-! ## At most one equation of the other tuple can block a given equation -/

variable {inst}

omit [Fintype ι] in
/-- The variables of `e` that some *other* equation of the family `U` also uses. -/
def blocked (inst : ThreeLin ι E) (U : Finset E) (e : E) : Finset ι := by
  classical
  exact (inst.vars e).filter fun i => ∃ e' ∈ U, e' ≠ e ∧ i ∈ inst.vars e'

omit [Fintype ι] in
theorem mem_blocked {U : Finset E} {e : E} {i : ι} :
    i ∈ blocked inst U e ↔ i ∈ inst.vars e ∧ ∃ e' ∈ U, e' ≠ e ∧ i ∈ inst.vars e' := by
  classical
  rw [blocked, Finset.mem_filter]

omit [Fintype ι] in
/-- If fewer than all variables of `e` are blocked, then `e` owns a variable that no other
equation of `U` uses. -/
theorem exists_private_of_card_blocked_lt {U : Finset E} {e : E}
    (h : (blocked inst U e).card < (inst.vars e).card) :
    ∃ i ∈ inst.vars e, ∀ e' ∈ U, e' ≠ e → i ∉ inst.vars e' := by
  classical
  have hsub : blocked inst U e ⊆ inst.vars e := by
    intro i hi
    exact (mem_blocked.1 hi).1
  obtain ⟨i, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (by simpa using h)
  refine ⟨i, hi.1, ?_⟩
  intro e' he' hne hmem
  exact hi.2 (mem_blocked.2 ⟨hi.1, e', he', hne, hmem⟩)

omit [Fintype ι] in
/-- **The counting step.**  If `U` satisfies legitimacy condition (a), `U'` satisfies condition
(b) and the instance satisfies the sharing bound, then at most one variable of an equation
`e ∈ U` is used by another equation of `U ∪ U'`.

Condition (b) for `U'` forbids two of its equations from meeting `e` at all, and the sharing
bound then limits the single offending equation to one variable. -/
theorem card_blocked_le_one {U U' : Finset E} {e : E}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U) (hbU' : inst.LegitB U')
    (he : e ∈ U) :
    (blocked inst (U ∪ U') e).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro i hi j hj
  obtain ⟨hie, ei, hei, hine, hiei⟩ := mem_blocked.1 hi
  obtain ⟨hje, ej, hej, hjne, hjej⟩ := mem_blocked.1 hj
  -- a blocking equation cannot come from `U` itself, by legitimacy (a)
  have hmemU' : ∀ {f : E} {x : ι}, f ∈ U ∪ U' → f ≠ e → x ∈ inst.vars e →
      x ∈ inst.vars f → f ∈ U' := by
    intro f x hf hfe hxe hxf
    rcases Finset.mem_union.1 hf with hfU | hfU'
    · exact absurd (Finset.disjoint_left.1 (hU e he f hfU (Ne.symm hfe)) hxe) (by
        simpa using hxf)
    · exact hfU'
  have heiU' : ei ∈ U' := hmemU' hei hine hie hiei
  have hejU' : ej ∈ U' := hmemU' hej hjne hje hjej
  by_cases hee : ei = ej
  · -- one blocking equation: it shares at most one variable with `e`
    subst hee
    by_contra hij
    have h2 : ({i, j} : Finset ι) ⊆ inst.vars e ∩ inst.vars ei := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_inter.2 ⟨hie, hiei⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_inter.2 ⟨hje, hjej⟩
    have hcard : (2 : ℕ) ≤ (inst.vars e ∩ inst.vars ei).card := by
      calc (2 : ℕ) = ({i, j} : Finset ι).card := by rw [Finset.card_insert_of_notMem (by
            simpa using hij), Finset.card_singleton]
        _ ≤ _ := Finset.card_le_card h2
    have := hthin e ei (Ne.symm hine)
    omega
  · -- two distinct blocking equations of `U'` would put `i` and `j` together in `e`
    exact absurd (hbU' ei heiU' ej hejU' hee i hiei j hjej e hie hje) (by simp)

/-! ## Separation of a union of two legitimate tuples -/

omit [Fintype ι] in
/-- Every equation `e ∈ U` owns a variable that no other equation of `U ∪ U'` uses, when `U`
satisfies legitimacy condition (a) and `U'` condition (b). -/
theorem exists_private_of_legit {U U' : Finset E} {e : E}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U) (hbU' : inst.LegitB U')
    (he : e ∈ U) :
    ∃ i ∈ inst.vars e, ∀ f ∈ U ∪ U', f ≠ e → i ∉ inst.vars f := by
  refine exists_private_of_card_blocked_lt ?_
  have h1 := card_blocked_le_one hthin hU hbU' he
  rw [inst.card_vars e]
  omega

omit [Fintype ι] in
/-- **The union of two legitimate tuples is separated.**  This is the hypothesis of
`unfoldAt_agree`, so the unfolding claim holds for any pair of legitimate tuples of an instance
satisfying the sharing bound. -/
theorem separated_union {U₁ U₂ : Finset E}
    (hthin : inst.PairwiseThin)
    (hU₁ : inst.Legit U₁) (hU₂ : inst.Legit U₂)
    (hb₁ : inst.LegitB U₁) (hb₂ : inst.LegitB U₂) :
    inst.Separated (U₁ ∪ U₂) := by
  classical
  intro e he
  rcases Finset.mem_union.1 he with he₁ | he₂
  · exact exists_private_of_legit hthin hU₁ hb₂ he₁
  · obtain ⟨i, hi, hpriv⟩ := exists_private_of_legit hthin hU₂ hb₁ he₂
    refine ⟨i, hi, ?_⟩
    intro f hf hne
    exact hpriv f (by rw [Finset.union_comm]; exact hf) hne

/-! ## The unfolding claim from conditions on the instance -/

/-- **The unfolding claim of Section 4.2, in terms of the source instance.**  Two unfoldings of
the same `σ : R → F₂` agree on any common subspace `D ⊆ L₁ ∩ L₂`, given that two distinct
equations share at most one variable, the two tuples are legitimate, and `R` meets `H_{U₁}`,
`H_{U₂}` and `H_{U₁} + H_{U₂}` trivially. -/
theorem unfoldAt_agree_of_regular {R L₁ L₂ D : Submodule F2 (Space ι)} {U₁ U₂ : Finset E}
    (hthin : inst.PairwiseThin)
    (hU₁ : inst.Legit U₁) (hU₂ : inst.Legit U₂)
    (hb₁ : inst.LegitB U₁) (hb₂ : inst.LegitB U₂)
    (hR₁ : R ⊓ inst.eqSpace U₁ = ⊥) (hR₂ : R ⊓ inst.eqSpace U₂ = ⊥)
    (hRH : R ⊓ (inst.eqSpace U₁ ⊔ inst.eqSpace U₂) = ⊥)
    (σ : LocalFun R)
    (hL₁ : L₁ ≤ R ⊔ inst.eqSpace U₁) (hL₂ : L₂ ≤ R ⊔ inst.eqSpace U₂)
    (hD₁ : D ≤ L₁) (hD₂ : D ≤ L₂) :
    resLE hD₁ (unfoldAt hR₁ σ hL₁) = resLE hD₂ (unfoldAt hR₂ σ hL₂) :=
  unfoldAt_agree hU₁ hU₂ (separated_union hthin hU₁ hU₂ hb₁ hb₂) hR₁ hR₂ hRH σ hL₁ hL₂ hD₁ hD₂

end ThreeLin

end UniqueGames.DKKMS
