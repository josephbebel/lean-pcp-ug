import Hardness.Feige.Regularization.Reduction

/-!
# Feige Proposition 2.1.2: the reduced formula is 5-regular

Every variable of `Hardness.Feige.reduce ψ` occupies exactly five clause slots.  With the three
distinct variables per clause already built into `Hardness.HastadKhot.Clause3`, this is Feige's
3CNF-5 shape; the clause count `5n/3` then follows from `Hardness.Feige.numClauses_of_is3CNF5`.
-/

noncomputable section

namespace Hardness.Feige

open HastadKhot

/-! ## Counting the fibre of a bijection -/

/-- The fibre of a bijection is a singleton. -/
theorem card_filter_eq_one_of_bijective {ι α : Type*} [Fintype ι] [DecidableEq α]
    {g : ι → α} (hg : Function.Bijective g) (a : α) :
    (Finset.univ.filter fun i => g i = a).card = 1 := by
  refine Finset.card_eq_one.mpr ⟨(Equiv.ofBijective g hg).symm a, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    exact hg.1 (h.trans (Equiv.ofBijective_apply_symm_apply g hg a).symm)
  · rintro rfl
    exact Equiv.ofBijective_apply_symm_apply g hg a

/-- The sum form of `card_filter_eq_one_of_bijective`. -/
theorem sum_ite_eq_one_of_bijective {ι α : Type*} [Fintype ι] [DecidableEq α]
    {g : ι → α} (hg : Function.Bijective g) (a : α) :
    ∑ i, (if g i = a then 1 else 0) = 1 := by
  rw [← Finset.card_filter]
  exact card_filter_eq_one_of_bijective hg a

/-- The doubly-indexed form: the family of clause indices is itself a product. -/
theorem sum_sum_ite_eq_one_of_bijective {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]
    {g : ι → κ → α} (hg : Function.Bijective fun p : ι × κ => g p.1 p.2) (a : α) :
    ∑ i, ∑ j, (if g i j = a then 1 else 0) = 1 := by
  rw [← Fintype.sum_prod_type']
  exact sum_ite_eq_one_of_bijective hg a

/-- Summing the indicator of a bijection over a product counts the second factor. -/
theorem sum_prod_ite_eq_card {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]
    {g : ι → α} (hg : Function.Bijective g) (a : α) :
    ∑ p : ι × κ, (if g p.1 = a then 1 else 0) = Fintype.card κ := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [sum_ite_eq_one_of_bijective hg a]

/-- The identity case of `sum_prod_ite_eq_card`. -/
theorem sum_prod_ite_fst_eq_card {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (a : ι) :
    ∑ p : ι × κ, (if p.1 = a then 1 else 0) = Fintype.card κ :=
  sum_prod_ite_eq_card Function.bijective_id a

/-- The `Finset.card` form of `sum_prod_ite_fst_eq_card`: fixing the first coordinate of a pair
leaves the second free. -/
@[simp] theorem card_filter_fst_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (a : ι) :
    (Finset.univ.filter fun p : ι × κ => p.1 = a).card = Fintype.card κ := by
  rw [Finset.card_filter]
  exact sum_prod_ite_fst_eq_card a

/-! ## The clauses, family by family -/

theorem mkSlot_eq_iff (ψ : CNFB) {k k' : Fin ψ.numClauses} {i i' : Fin 3} {d d' : Fin 2} :
    mkSlot ψ k i d = mkSlot ψ k' i' d' ↔ k = k' ∧ i = i' ∧ d = d' := by
  constructor
  · intro h
    simpa [Prod.ext_iff] using (slotEquiv ψ).symm.injective h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp] theorem clauseOf_orig (ψ : CNFB) (a : Fin ψ.numClauses × Fin 2) :
    clauseOf ψ (Sum.inl a) = origClause ψ a.1 a.2 := rfl

@[simp] theorem clauseOf_cyc (ψ : CNFB) (a : Slot ψ × Fin 2) :
    clauseOf ψ (Sum.inr (Sum.inl a)) = cycClause ψ a.1 a.2 := rfl

@[simp] theorem clauseOf_force (ψ : CNFB) (a : Slot ψ × Fin 2 × (Bool × Bool)) :
    clauseOf ψ (Sum.inr (Sum.inr (Sum.inl a))) = forceClause ψ a.1 a.2.1 a.2.2 := rfl

@[simp] theorem clauseOf_fill (ψ : CNFB) (a : Fin ψ.numClauses × Fin 8) :
    clauseOf ψ (Sum.inr (Sum.inr (Sum.inr a))) = fillClause ψ a.1 a.2 := rfl

/-- The cyclic successor is a permutation of the slots. -/
theorem nextSlot_bijective (ψ : CNFB) : Function.Bijective (nextSlot ψ) :=
  Finite.injective_iff_bijective.mp (nextSlot_injective ψ)

/-- The original clauses list every slot exactly once: `((k, d), i) ↦ mkSlot ψ k i d` is a
bijection onto the slots. -/
theorem orig_bijective (ψ : CNFB) :
    Function.Bijective fun q : (Fin ψ.numClauses × Fin 2) × Fin 3 => mkSlot ψ q.1.1 q.2 q.1.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, d⟩, i⟩ ⟨⟨k', d'⟩, i'⟩ h
    obtain ⟨rfl, rfl, rfl⟩ := (mkSlot_eq_iff ψ).mp h
    rfl
  · simp [Slot]
    ring

/-- The dummy `z` written at position `i` of the filler clause `(k, t)`. -/
def fillVar (ψ : CNFB) (k : Fin ψ.numClauses) (t : Fin 8) (i : Fin 3) :
    Slot ψ × Fin 2 × Fin 2 :=
  (mkSlot ψ k (fillEquiv (t, i)).1.1 (fillEquiv (t, i)).1.2,
    (fillEquiv (t, i)).2.1, (fillEquiv (t, i)).2.2)

@[simp] theorem fillClause_var (ψ : CNFB) (k : Fin ψ.numClauses) (t : Fin 8) (i : Fin 3) :
    (fillClause ψ k t).var i = Sum.inr (Sum.inr (fillVar ψ k t i)) := rfl

/-- The filler clauses list every dummy `z` exactly once. -/
theorem fill_bijective (ψ : CNFB) :
    Function.Bijective fun q : (Fin ψ.numClauses × Fin 8) × Fin 3 => fillVar ψ q.1.1 q.1.2 q.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, t⟩, i⟩ ⟨⟨k', t'⟩, i'⟩ h
    simp only [fillVar, Prod.mk.injEq] at h
    obtain ⟨hs, hc, he⟩ := h
    obtain ⟨rfl, h1, h2⟩ := (mkSlot_eq_iff ψ).mp hs
    have : fillEquiv (t, i) = fillEquiv (t', i') :=
      Prod.ext (Prod.ext h1 h2) (Prod.ext hc he)
    have := fillEquiv.injective this
    simp_all [Prod.ext_iff]
  · simp [Slot]
    ring

/-! ## The four families of slots

The slots of `reduce ψ` split into the four clause families, and the occurrence count of a variable
is the sum of its four family counts.
-/

/-- The slots of the original clauses carrying `x`. -/
def origCount (ψ : CNFB) (x : Var5 ψ) : ℕ :=
  ∑ a : Fin ψ.numClauses × Fin 2, ∑ i : Fin 3,
    if (origClause ψ a.1 a.2).var i = x then 1 else 0

/-- The slots of the cycle clauses carrying `x`. -/
def cycCount (ψ : CNFB) (x : Var5 ψ) : ℕ :=
  ∑ a : Slot ψ × Fin 2, ∑ i : Fin 3, if (cycClause ψ a.1 a.2).var i = x then 1 else 0

/-- The slots of the forcing clauses carrying `x`. -/
def forceCount (ψ : CNFB) (x : Var5 ψ) : ℕ :=
  ∑ a : Slot ψ × Fin 2 × (Bool × Bool), ∑ i : Fin 3,
    if (forceClause ψ a.1 a.2.1 a.2.2).var i = x then 1 else 0

/-- The slots of the filler clauses carrying `x`. -/
def fillCount (ψ : CNFB) (x : Var5 ψ) : ℕ :=
  ∑ a : Fin ψ.numClauses × Fin 8, ∑ i : Fin 3, if (fillClause ψ a.1 a.2).var i = x then 1 else 0

/-- The number of clause slots of `reduce ψ` carrying `x` is the sum of its counts in the four
clause families. -/
theorem occ_count_split (ψ : CNFB) (x : Var5 ψ) :
    (Finset.univ.filter fun p : Cl ψ × Fin 3 => (clauseOf ψ p.1).var p.2 = x).card
      = origCount ψ x + cycCount ψ x + forceCount ψ x + fillCount ψ x := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, clauseOf_orig, clauseOf_cyc, clauseOf_force, clauseOf_fill]
  simp only [origCount, cycCount, forceCount, fillCount]
  ac_rfl

/-! ## The four families, variable by variable -/

@[simp] theorem origClause_var (ψ : CNFB) (k : Fin ψ.numClauses) (d : Fin 2) (i : Fin 3) :
    (origClause ψ k d).var i = Sum.inl (mkSlot ψ k i d) := rfl

theorem origCount_inl (ψ : CNFB) (s : Slot ψ) : origCount ψ (Sum.inl s) = 1 := by
  simp only [origCount, origClause_var, Sum.inl.injEq]
  exact sum_sum_ite_eq_one_of_bijective (orig_bijective ψ) s

theorem origCount_inr (ψ : CNFB) (y : (Slot ψ × Fin 2) ⊕ (Slot ψ × Fin 2 × Fin 2)) :
    origCount ψ (Sum.inr y) = 0 := by
  simp [origCount]

theorem cycCount_inl (ψ : CNFB) (s : Slot ψ) : cycCount ψ (Sum.inl s) = 4 := by
  simp only [cycCount, Fin.sum_univ_three, cycClause, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Sum.inl.injEq, reduceCtorEq,
    ite_false, add_zero]
  rw [Finset.sum_add_distrib, sum_prod_ite_fst_eq_card,
    sum_prod_ite_eq_card (nextSlot_bijective ψ)]
  simp

theorem cycCount_y (ψ : CNFB) (s : Slot ψ) (c : Fin 2) :
    cycCount ψ (Sum.inr (Sum.inl (s, c))) = 1 := by
  simp only [cycCount, Fin.sum_univ_three, cycClause, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, reduceCtorEq, ite_false, zero_add,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.eta]
  simp

theorem cycCount_z (ψ : CNFB) (s : Slot ψ) (c e : Fin 2) :
    cycCount ψ (Sum.inr (Sum.inr (s, c, e))) = 0 := by
  simp only [cycCount, Fin.sum_univ_three, cycClause, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Sum.inr.injEq, reduceCtorEq,
    ite_false, add_zero, Finset.sum_const_zero]

theorem forceCount_inl (ψ : CNFB) (s : Slot ψ) : forceCount ψ (Sum.inl s) = 0 := by
  simp [forceCount, Fin.sum_univ_three, forceClause]

theorem forceCount_y (ψ : CNFB) (s : Slot ψ) (c : Fin 2) :
    forceCount ψ (Sum.inr (Sum.inl (s, c))) = 4 := by
  simp [forceCount, Fin.sum_univ_three, forceClause, Fintype.sum_prod_type, ite_and,
    Finset.sum_ite_eq']

theorem forceCount_z (ψ : CNFB) (s : Slot ψ) (c e : Fin 2) :
    forceCount ψ (Sum.inr (Sum.inr (s, c, e))) = 4 := by
  fin_cases e <;>
    simp [forceCount, Fin.sum_univ_three, forceClause, Fintype.sum_prod_type, ite_and,
      Finset.sum_ite_eq']

theorem fillCount_inl (ψ : CNFB) (s : Slot ψ) : fillCount ψ (Sum.inl s) = 0 := by
  simp [fillCount]

theorem fillCount_y (ψ : CNFB) (s : Slot ψ) (c : Fin 2) :
    fillCount ψ (Sum.inr (Sum.inl (s, c))) = 0 := by
  simp [fillCount]

theorem fillCount_z (ψ : CNFB) (s : Slot ψ) (c e : Fin 2) :
    fillCount ψ (Sum.inr (Sum.inr (s, c, e))) = 1 := by
  simp only [fillCount, fillClause_var, Sum.inr.injEq]
  exact sum_sum_ite_eq_one_of_bijective (fill_bijective ψ) (s, c, e)

/-! ## The three cases -/

theorem occ_count_inl (ψ : CNFB) (s : Slot ψ) :
    (Finset.univ.filter fun p : Cl ψ × Fin 3 =>
      (clauseOf ψ p.1).var p.2 = (Sum.inl s : Var5 ψ)).card = 5 := by
  rw [occ_count_split, origCount_inl, cycCount_inl, forceCount_inl, fillCount_inl]

theorem occ_count_y (ψ : CNFB) (s : Slot ψ) (c : Fin 2) :
    (Finset.univ.filter fun p : Cl ψ × Fin 3 =>
      (clauseOf ψ p.1).var p.2 = (Sum.inr (Sum.inl (s, c)) : Var5 ψ)).card = 5 := by
  rw [occ_count_split, origCount_inr, cycCount_y, forceCount_y, fillCount_y]

theorem occ_count_z (ψ : CNFB) (s : Slot ψ) (c : Fin 2) (e : Fin 2) :
    (Finset.univ.filter fun p : Cl ψ × Fin 3 =>
      (clauseOf ψ p.1).var p.2 = (Sum.inr (Sum.inr (s, c, e)) : Var5 ψ)).card = 5 := by
  rw [occ_count_split, origCount_inr, cycCount_z, forceCount_z, fillCount_z]

theorem occ_count_clauseOf (ψ : CNFB) (x : Var5 ψ) :
    (Finset.univ.filter fun p : Cl ψ × Fin 3 => (clauseOf ψ p.1).var p.2 = x).card = 5 := by
  match x with
  | Sum.inl s => exact occ_count_inl ψ s
  | Sum.inr (Sum.inl (s, c)) => exact occ_count_y ψ s c
  | Sum.inr (Sum.inr (s, c, e)) => exact occ_count_z ψ s c e

set_option synthInstance.maxSize 400 in
/-- The reduced formula is 3CNF-5: every variable occurs in exactly five clauses. -/
theorem is3CNF5_reduce (ψ : CNFB) : Is3CNF5 (reduce ψ) := by
  rw [reduce]
  exact is3CNF5_ofIndexed (clauseNumbering ψ) (occ_count_clauseOf ψ)

/-- The reduced formula has `42 m` variables, consistent with `3 · 70 m = 5 · 42 m`. -/
theorem card_Var5 (ψ : CNFB) : Fintype.card (Var5 ψ) = 42 * ψ.numClauses := by
  simp [Var5, Fintype.card_sum, Fintype.card_prod]
  ring

end Hardness.Feige

end
