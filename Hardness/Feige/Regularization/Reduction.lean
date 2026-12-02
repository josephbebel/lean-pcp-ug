import Hardness.Feige.Regularization.Cyclic
import Hardness.Feige.Regularization.Indexed

/-!
# Feige Proposition 2.1.2: the regularisation reduction 3CNF-B → 3CNF-5

Reference: U. Feige, *A threshold of ln n for approximating set cover*, J. ACM **45**(4):634–652,
1998, §2.1, proof of Proposition 2.1.2.  Feige sketches the reduction and leaves its four
properties to the reader.  This file defines the reduction `reduce` and proves properties (2)
(satisfiability is preserved, `satisfiable_reduce`) and (3) (the clause count is multiplied by
`70`, `numClauses_reduce`); the 3CNF-5 shape is proved in `Hardness.Feige.Regularization.Regular`
and the gap (property (4)) in `Hardness.Feige.Regularization.Soundness`.

## The construction

Fix a source formula `ψ` with `m` clauses (three literals per clause, repetitions allowed, every
variable in at most `B` clauses).

*Occurrence variables.*  Feige replaces each occurrence of a variable `x` by a fresh `xᵢ` and
chains the copies in a cycle, which needs at least two copies per variable.  Feige gets this by
assuming `b ≥ 2` "without loss of generality"; here it holds by construction, taking two copies of
every slot: `Slot ψ` has `6m` elements `(k, i, d)` (clause `k`, position `i`, copy `d`), and the
original clause `k` is written twice, once on the `d = 0` copies and once on the `d = 1` copies.
So each source variable owns at least two occurrence variables, and no cycle is degenerate.

*Cycle clauses.*  For each slot `s`, `nextSlot ψ s` is the next slot carrying the same source
variable, cyclically (`Hardness.Feige.nextIn`).  The two clauses `(x_s ∨ ¬x_{next s})` and
`(¬x_s ∨ x_{next s})` force `x_s = x_{next s}`; since they have only two literals they are padded
with `¬y` for a dummy `y` of their own, forced to `1`, as in Feige.

*Forcing clauses.*  Each dummy `y` comes with `(y ∨ ±z₁ ∨ ±z₂)`, four clauses which force `y = 1`
and give `y` four more occurrences, five in all counting its padding slot.

*Filler clauses.*  The `z`s then have four occurrences each and need a fifth; the all-positive
filler clauses `(z ∨ z' ∨ z'')` supply it, and they are satisfied by the all-`1` assignment, so
they cost nothing.  Each source clause contributes exactly `24` `z`s, i.e. exactly `8` filler
clauses; this is why no `w` variables (Feige's divisibility padding) are needed.

Counts: `2m` original, `12m` cycle, `48m` forcing and `8m` filler clauses, `70m` in all, over
`6m + 12m + 24m = 42m` variables, and `3 · 70m = 5 · 42m`, as `Is3CNF5` forces.

## Departures from the published argument

In three places the construction is simpler than the text.

* Feige's "`b` is bounded from above by some universal constant, and without loss of generality,
  we also assume that `b ≥ 2`" holds by construction rather than by assumption: two copies of
  every slot make every fibre have at least two elements, so no cycle is a self-loop and no
  side condition appears in the statement.
* Feige's padding of short clauses is not needed for the original clauses.  The source shape here
  is three literals with repetitions allowed, which represents a clause of one or two literals
  exactly; and occurrence-splitting sends the repeated literals to distinct fresh variables, so
  the clause already has three distinct variables.  The `¬y` padding and the four
  `(y ∨ ±z₁ ∨ ±z₂)` clauses are used only for the cycle clauses, which have two literals.
* Because each source clause owns exactly `24` dummies `z`, i.e. exactly `8` filler clauses, the
  variable count is automatically divisible by `3`.  Feige's "add a constant number of additional
  dummy variables `wᵢ` so that the total number of variables is divisible by 3" has no counterpart
  here.  Likewise `5n/3` is a theorem (`numClauses_of_is3CNF5`, by double counting the slots)
  rather than part of the definition.
-/

noncomputable section

namespace Hardness.Feige

open HastadKhot

/-! ## Slots -/

/-- The slots of the doubled source formula: `6m` of them, indexed as `(clause, position, copy)`
through `slotEquiv`.  Taken as a `Fin` type so that `Hardness.Feige.nextIn`'s ambient linear order
is the one already on `Fin`. -/
abbrev Slot (ψ : CNFB) := Fin (6 * ψ.numClauses)

/-- The decoding of a slot into clause, position and copy. -/
def slotEquiv (ψ : CNFB) : Slot ψ ≃ Fin ψ.numClauses × Fin 3 × Fin 2 :=
  (finCongr (by omega : 6 * ψ.numClauses = ψ.numClauses * (3 * 2))).trans
    (finProdFinEquiv.symm.trans ((Equiv.refl (Fin ψ.numClauses)).prodCongr finProdFinEquiv.symm))

/-- The slot at clause `k`, position `i`, copy `d`. -/
def mkSlot (ψ : CNFB) (k : Fin ψ.numClauses) (i : Fin 3) (d : Fin 2) : Slot ψ :=
  (slotEquiv ψ).symm (k, i, d)

/-- Clause-major slot numbering, with copy as the low digit. -/
@[simp] theorem mkSlot_val (ψ : CNFB) (k : Fin ψ.numClauses) (i : Fin 3) (d : Fin 2) :
    (mkSlot ψ k i d : ℕ) = d + 2 * i + 6 * k := by
  change (d : ℕ) + 2 * i + (3 * 2) * k = _
  ring

/-- The source variable carried by a slot. -/
def slotVar (ψ : CNFB) (s : Slot ψ) : ℕ :=
  ψ.var (slotEquiv ψ s).1 (slotEquiv ψ s).2.1

@[simp] theorem slotVar_mkSlot (ψ : CNFB) (k : Fin ψ.numClauses) (i : Fin 3) (d : Fin 2) :
    slotVar ψ (mkSlot ψ k i d) = ψ.var k i := by
  simp [slotVar, mkSlot]

theorem mkSlot_injective (ψ : CNFB) :
    Function.Injective fun p : Fin ψ.numClauses × Fin 3 × Fin 2 => mkSlot ψ p.1 p.2.1 p.2.2 := by
  intro p q h
  have := (slotEquiv ψ).symm.injective h
  simpa [Prod.ext_iff] using this

theorem mkSlot_ne_of_pos_ne (ψ : CNFB) (k : Fin ψ.numClauses) {i j : Fin 3} (d : Fin 2)
    (h : i ≠ j) : mkSlot ψ k i d ≠ mkSlot ψ k j d := by
  intro hc
  exact h (by simpa [Prod.ext_iff] using (slotEquiv ψ).symm.injective hc)

theorem mkSlot_ne_of_copy_ne (ψ : CNFB) (k : Fin ψ.numClauses) (i : Fin 3) {d e : Fin 2}
    (h : d ≠ e) : mkSlot ψ k i d ≠ mkSlot ψ k i e := by
  intro hc
  exact h (by simpa [Prod.ext_iff] using (slotEquiv ψ).symm.injective hc)

theorem mkSlot_slotEquiv (ψ : CNFB) (s : Slot ψ) :
    mkSlot ψ (slotEquiv ψ s).1 (slotEquiv ψ s).2.1 (slotEquiv ψ s).2.2 = s := by
  simp [mkSlot]

/-- Every fibre of `slotVar ψ` has at least two slots: the two copies of a slot of the source
formula carry the same source variable, so the cycle below is never degenerate. -/
theorem two_le_fibre_card (ψ : CNFB) (s : Slot ψ) :
    2 ≤ (fibre (slotVar ψ) (slotVar ψ s)).card := by
  classical
  set k := (slotEquiv ψ s).1
  set i := (slotEquiv ψ s).2.1
  have h0 : mkSlot ψ k i 0 ∈ fibre (slotVar ψ) (slotVar ψ s) := by
    rw [mem_fibre, slotVar_mkSlot]
    simp [slotVar, k, i]
  have h1 : mkSlot ψ k i 1 ∈ fibre (slotVar ψ) (slotVar ψ s) := by
    rw [mem_fibre, slotVar_mkSlot]
    simp [slotVar, k, i]
  have hne : mkSlot ψ k i 0 ≠ mkSlot ψ k i 1 := mkSlot_ne_of_copy_ne ψ k i (by decide)
  have := Finset.one_lt_card.mpr ⟨_, h0, _, h1, hne⟩
  omega

/-- The cyclic successor of a slot inside its own source variable's fibre. -/
def nextSlot (ψ : CNFB) (s : Slot ψ) : Slot ψ := nextIn (slotVar ψ) s

@[simp] theorem slotVar_nextSlot (ψ : CNFB) (s : Slot ψ) :
    slotVar ψ (nextSlot ψ s) = slotVar ψ s := val_nextIn _ s

theorem nextSlot_ne (ψ : CNFB) (s : Slot ψ) : nextSlot ψ s ≠ s :=
  nextIn_ne _ s (two_le_fibre_card ψ s)

theorem nextSlot_injective (ψ : CNFB) : Function.Injective (nextSlot ψ) :=
  nextIn_injective _ (two_le_fibre_card ψ)

/-- Connectivity: if a Boolean labelling of the slots is constant along `nextSlot`, it is
constant on each source variable's fibre. -/
theorem eq_of_forall_eq_nextSlot (ψ : CNFB) (f : Slot ψ → Bool)
    (hf : ∀ s, f s = f (nextSlot ψ s)) {s t : Slot ψ} (h : slotVar ψ s = slotVar ψ t) :
    f s = f t :=
  eq_of_forall_eq_nextIn (two_le_fibre_card ψ) f hf h

/-- A disagreement inside a fibre is witnessed by a violated cycle edge of that same fibre.
The locality (`slotVar ψ u = slotVar ψ s`, not just some `u` anywhere in the formula) is what
makes the charging argument of `Hardness.Feige.Regularization.Soundness` at most `B`-to-one. -/
theorem exists_slot_ne_nextSlot (ψ : CNFB) (f : Slot ψ → Bool) {s t : Slot ψ}
    (hst : slotVar ψ s = slotVar ψ t) (hf : f s ≠ f t) :
    ∃ u, slotVar ψ u = slotVar ψ s ∧ f u ≠ f (nextSlot ψ u) := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ u, (if slotVar ψ u = slotVar ψ s then f u else false)
      = (if slotVar ψ (nextSlot ψ u) = slotVar ψ s then f (nextSlot ψ u) else false) := by
    intro u
    by_cases hu : slotVar ψ u = slotVar ψ s
    · simp [hu, hcon u hu]
    · simp [hu]
  have hgst := eq_of_forall_eq_nextSlot ψ
    (fun u => if slotVar ψ u = slotVar ψ s then f u else false) hstep hst
  exact hf (by simpa [hst] using hgst)

/-! ## Variables and clauses of the reduced formula -/

/-- The variables of the reduced formula: an occurrence variable per slot, a padding dummy `y` per
cycle clause, and two dummies `z` per padding dummy. -/
abbrev Var5 (ψ : CNFB) := Slot ψ ⊕ (Slot ψ × Fin 2) ⊕ (Slot ψ × Fin 2 × Fin 2)

/-- The clauses of the reduced formula: `2m` original (each source clause on each copy), `12m`
cycle, `48m` forcing and `8m` filler. -/
abbrev Cl (ψ : CNFB) :=
  (Fin ψ.numClauses × Fin 2) ⊕ (Slot ψ × Fin 2) ⊕ (Slot ψ × Fin 2 × (Bool × Bool)) ⊕
    (Fin ψ.numClauses × Fin 8)

/-- Explicit mixed-radix numbering of the three variable families. -/
def var5Numbering (ψ : CNFB) : Var5 ψ ≃ Fin (Fintype.card (Var5 ψ)) :=
  let y : (Slot ψ × Fin 2) ≃ Fin (6 * ψ.numClauses * 2) := finProdFinEquiv
  let z : (Slot ψ × Fin 2 × Fin 2) ≃ Fin (6 * ψ.numClauses * 4) :=
    ((Equiv.refl (Slot ψ)).prodCongr
      (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)).trans finProdFinEquiv
  let packed := (((Equiv.refl (Slot ψ)).sumCongr
    (finSumFinEquiv : Fin (6 * ψ.numClauses * 2) ⊕ Fin (6 * ψ.numClauses * 4) ≃ _)).trans
      finSumFinEquiv)
  (((Equiv.refl (Slot ψ)).sumCongr (y.sumCongr z)).trans packed).trans
    (finCongr (by simp [Var5, Slot]))

/-- Explicit mixed-radix numbering of the four clause families. -/
def clauseNumbering (ψ : CNFB) : Cl ψ ≃ Fin (Fintype.card (Cl ψ)) :=
  let o : (Fin ψ.numClauses × Fin 2) ≃ Fin (ψ.numClauses * 2) := finProdFinEquiv
  let c : (Slot ψ × Fin 2) ≃ Fin (6 * ψ.numClauses * 2) := finProdFinEquiv
  let b : (Bool × Bool) ≃ Fin 4 :=
    (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let f : (Slot ψ × Fin 2 × (Bool × Bool)) ≃ Fin (6 * ψ.numClauses * 8) :=
    ((Equiv.refl (Slot ψ)).prodCongr
      (((Equiv.refl (Fin 2)).prodCongr b).trans finProdFinEquiv)).trans finProdFinEquiv
  let t : (Fin ψ.numClauses × Fin 8) ≃ Fin (ψ.numClauses * 8) := finProdFinEquiv
  let packed := (((Equiv.refl (Fin (ψ.numClauses * 2))).sumCongr
    (((Equiv.refl (Fin (6 * ψ.numClauses * 2))).sumCongr
      (finSumFinEquiv : Fin (6 * ψ.numClauses * 8) ⊕ Fin (ψ.numClauses * 8) ≃ _)).trans
        finSumFinEquiv)).trans finSumFinEquiv)
  ((o.sumCongr (c.sumCongr (f.sumCongr t))).trans packed).trans
    (finCongr (by simp [Cl, Slot]))

/-- The `i`-th `z` of the filler clause `(k, t)`, as a quadruple `((position, copy), cycle, index)`.
`fillEquiv` is a bijection because a source clause owns `3 · 2 · 2 · 2 = 24` dummies `z`, exactly
`8` filler clauses' worth. -/
def fillEquiv : Fin 8 × Fin 3 ≃ (Fin 3 × Fin 2) × Fin 2 × Fin 2 :=
  let out : ((Fin 3 × Fin 2) × Fin 2 × Fin 2) ≃ Fin 24 :=
    (((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).prodCongr
      (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)).trans finProdFinEquiv)
  finProdFinEquiv.trans out.symm

/-- The two filler coordinate systems use the same index in the 24-element block. -/
theorem fillEquiv_flat_index (q : (Fin 3 × Fin 2) × Fin 2 × Fin 2) :
    (finProdFinEquiv (fillEquiv.symm q) : ℕ) =
      (q.2.2 : ℕ) + 2 * q.2.1 + 4 * q.1.2 + 8 * q.1.1 := by
  let out : ((Fin 3 × Fin 2) × Fin 2 × Fin 2) ≃ Fin 24 :=
    (((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).prodCongr
      (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)).trans finProdFinEquiv)
  change ((finProdFinEquiv : Fin 8 × Fin 3 ≃ Fin 24)
    ((finProdFinEquiv : Fin 8 × Fin 3 ≃ Fin 24).symm (out q)) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  change (q.2.2 : ℕ) + 2 * q.2.1 + (2 * 2) * (q.1.2 + 2 * q.1.1) = _
  ring

/-- The original clause `k`, written on the copy-`d` occurrence variables. -/
def origClause (ψ : CNFB) (k : Fin ψ.numClauses) (d : Fin 2) : Clause3 (Var5 ψ) where
  var i := Sum.inl (mkSlot ψ k i d)
  val i := ψ.sign k i
  var_inj := by
    refine injective_three ?_ ?_ ?_ <;>
      exact fun h => mkSlot_ne_of_pos_ne ψ k d (by decide) (Sum.inl_injective h)

/-- The cycle clause at slot `s`: `(x_s ∨ ¬x_{next s} ∨ ¬y)` for `c = 0` and
`(¬x_s ∨ x_{next s} ∨ ¬y)` for `c = 1`. -/
def cycClause (ψ : CNFB) (s : Slot ψ) (c : Fin 2) : Clause3 (Var5 ψ) where
  var := ![Sum.inl s, Sum.inl (nextSlot ψ s), Sum.inr (Sum.inl (s, c))]
  val := ![decide (c = 0), decide (c = 1), false]
  var_inj := by
    refine injective_three ?_ ?_ ?_ <;> simp <;> exact fun h => (nextSlot_ne ψ s) h.symm

/-- The forcing clause `(y ∨ z₁^{t.1} ∨ z₂^{t.2})`; the four sign patterns `t` together force
`y = 1`. -/
def forceClause (ψ : CNFB) (s : Slot ψ) (c : Fin 2) (t : Bool × Bool) : Clause3 (Var5 ψ) where
  var := ![Sum.inr (Sum.inl (s, c)), Sum.inr (Sum.inr (s, c, 0)), Sum.inr (Sum.inr (s, c, 1))]
  val := ![true, t.1, t.2]
  var_inj := by
    refine injective_three ?_ ?_ ?_ <;> simp

/-- The all-positive filler clause `(z ∨ z' ∨ z'')`, giving three `z`s their fifth occurrence. -/
def fillClause (ψ : CNFB) (k : Fin ψ.numClauses) (t : Fin 8) : Clause3 (Var5 ψ) where
  var i :=
    Sum.inr (Sum.inr (mkSlot ψ k (fillEquiv (t, i)).1.1 (fillEquiv (t, i)).1.2,
      (fillEquiv (t, i)).2.1, (fillEquiv (t, i)).2.2))
  val _ := true
  var_inj := by
    intro a b hab
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hab
    obtain ⟨hs, hc, he⟩ := hab
    have : (fillEquiv (t, a)).1 = (fillEquiv (t, b)).1 := by
      have := (slotEquiv ψ).symm.injective hs
      simpa [mkSlot, Prod.ext_iff] using this
    have hfull : fillEquiv (t, a) = fillEquiv (t, b) := by
      exact Prod.ext this (Prod.ext hc he)
    exact (Prod.mk.injEq _ _ _ _ ▸ fillEquiv.injective hfull).2

/-- The clause of the reduced formula at index `c`. -/
def clauseOf (ψ : CNFB) : Cl ψ → Clause3 (Var5 ψ)
  | Sum.inl (k, d) => origClause ψ k d
  | Sum.inr (Sum.inl (s, c)) => cycClause ψ s c
  | Sum.inr (Sum.inr (Sum.inl (s, c, t))) => forceClause ψ s c t
  | Sum.inr (Sum.inr (Sum.inr (k, t))) => fillClause ψ k t

/-- The reduction: Feige's 3CNF-5 formula built from the 3CNF-B formula `ψ`, with clauses
`clauseOf ψ` numbered by `clauseNumbering ψ`. -/
def reduce (ψ : CNFB) : CNF3 (Var5 ψ) := ofIndexed (Cl ψ) (clauseNumbering ψ) (clauseOf ψ)

/-! ## Property (3): the clause count grows by a constant factor -/

theorem card_Cl (ψ : CNFB) : Fintype.card (Cl ψ) = 70 * ψ.numClauses := by
  simp [Cl, Fintype.card_sum, Fintype.card_prod]
  ring

/-- Property (3): `reduce ψ` has exactly `70 m` clauses, where `m` is the number of clauses of
`ψ`. -/
theorem numClauses_reduce (ψ : CNFB) : (reduce ψ).numClauses = 70 * ψ.numClauses := by
  rw [reduce, numClauses_ofIndexed, card_Cl]

/-! ## Property (2): satisfiability is preserved -/

/-- The assignment of `φ` read off an assignment of `ψ`: every occurrence variable gets the value
of the source variable it copies, and every dummy is set to `1`. -/
def lift (ψ : CNFB) (τ : ℕ → Bool) : Var5 ψ → Bool
  | Sum.inl s => τ (slotVar ψ s)
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr _) => true

theorem sat_origClause_lift {ψ : CNFB} {τ : ℕ → Bool} {k : Fin ψ.numClauses} (d : Fin 2)
    (h : ψ.ClauseSat τ k) : (origClause ψ k d).Sat (lift ψ τ) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simpa [origClause, lift] using hi⟩

theorem sat_cycClause_lift (ψ : CNFB) (τ : ℕ → Bool) (s : Slot ψ) (c : Fin 2) :
    (cycClause ψ s c).Sat (lift ψ τ) := by
  by_cases hb : τ (slotVar ψ s) = true
  · fin_cases c
    · exact ⟨0, by simp [cycClause, lift, hb]⟩
    · exact ⟨1, by simp [cycClause, lift, hb]⟩
  · simp only [Bool.not_eq_true] at hb
    fin_cases c
    · exact ⟨1, by simp [cycClause, lift, hb]⟩
    · exact ⟨0, by simp [cycClause, lift, hb]⟩

/-- Property (2): if `τ` satisfies `ψ`, then `lift ψ τ` satisfies `reduce ψ`. -/
theorem satBy_reduce_lift {ψ : CNFB} {τ : ℕ → Bool} (h : ψ.Sat τ) :
    (reduce ψ).SatBy (lift ψ τ) := by
  rw [reduce, satBy_ofIndexed]
  rintro (⟨k, d⟩ | ⟨s, c⟩ | ⟨s, c, t⟩ | ⟨k, t⟩)
  · exact sat_origClause_lift d (h k)
  · exact sat_cycClause_lift ψ τ s c
  · exact ⟨0, by simp [clauseOf, forceClause, lift]⟩
  · exact ⟨0, by simp [clauseOf, fillClause, lift]⟩

/-- If `ψ` is satisfiable then so is `reduce ψ`. -/
theorem satisfiable_reduce {ψ : CNFB} (h : ψ.Satisfiable) : ∃ σ, (reduce ψ).SatBy σ := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨lift ψ τ, satBy_reduce_lift hτ⟩

end Hardness.Feige
