import Hardness.Feige.Regularization.Reduction

/-!
# Feige Proposition 2.1.2, property (4): the unsatisfied fraction shrinks by at most a constant

Reference: U. Feige, *A threshold of ln n for approximating set cover*, J. ACM **45**(4):634–652,
1998, §2.1, property (4) of the reduction ("proof left to the reader").

Given an assignment `σ` of the reduced formula `φ = reduce ψ`, `descend ψ σ` reads off an
assignment of `ψ`: each source variable takes the value `σ` gives to a *chosen* one of its
occurrence variables.  The content of property (4) is that `descend ψ σ` is not much worse for `ψ`
than `σ` is for `φ`:

    unsatCount ψ (descend ψ σ) ≤ B · unsatCount φ σ.

Each source clause that `descend ψ σ` fails is *charged* to a clause of `φ` that `σ` fails.  There
are two cases.  If some occurrence variable of the clause disagrees with its cyclic successor —
`HasBadSlot` — then the cycle clause selected by `badCopy` has both of its occurrence literals
false, so it fails unless its padding dummy `y` is set to `0`, and in that case one of `y`'s four
forcing clauses fails; we charge to whichever it is.  Otherwise the whole cycle of every variable
of the clause is constant, so `φ`'s copy of the clause fails too, and we charge to that — a charge
that determines `k`.

The charge is at most `B`-to-one: a cycle or forcing target determines the slot, hence the source
variable, and at most `B` clauses of `ψ` contain a given variable.  That is where the
bounded-occurrence hypothesis is spent, and it is exactly Feige's parenthetical "(This is a
consequence of the fact that each variable appears a bounded number of times in `ψ`.)".
-/

noncomputable section

-- `Cl ψ` is a four-fold sum of products; the default instance-search size limit stops one step
-- short of `DecidableEq (Cl ψ)`, which the `Finset.filter`s below need.
set_option synthInstance.maxSize 400

namespace Hardness.Feige

open HastadKhot

/-! ## Reading an assignment of `ψ` off an assignment of `φ` -/

/-- The value a `φ`-assignment gives to a source variable: the value at a chosen occurrence. -/
def descend (ψ : CNFB) (σ : Var5 ψ → Bool) (x : ℕ) : Bool :=
  if h : (fibre (slotVar ψ) x).Nonempty then σ (Sum.inl h.choose) else false

theorem descend_spec (ψ : CNFB) (σ : Var5 ψ → Bool) (s : Slot ψ) :
    ∃ r : Slot ψ, slotVar ψ r = slotVar ψ s ∧ descend ψ σ (slotVar ψ s) = σ (Sum.inl r) := by
  have hne : (fibre (slotVar ψ) (slotVar ψ s)).Nonempty := ⟨s, mem_fibre.mpr rfl⟩
  exact ⟨hne.choose, mem_fibre.mp hne.choose_spec, by simp [descend, hne]⟩

/-! ## The charge map -/

/-- Some cycle edge inside the fibre of a variable of clause `k` is violated by `σ`. -/
def HasBadSlot (ψ : CNFB) (σ : Var5 ψ → Bool) (k : Fin ψ.numClauses) : Prop :=
  ∃ s : Slot ψ, (∃ i, ψ.var k i = slotVar ψ s) ∧ σ (Sum.inl s) ≠ σ (Sum.inl (nextSlot ψ s))

/-- The cycle copy whose clause is violated at a bad slot: `(x_s ∨ ¬x_{next s} ∨ ¬y)` when
`σ (x_s) = 0` and `(¬x_s ∨ x_{next s} ∨ ¬y)` when `σ (x_s) = 1`.  In both cases the two occurrence
literals of the selected clause are false. -/
def badCopy (ψ : CNFB) (σ : Var5 ψ → Bool) (s : Slot ψ) : Fin 2 :=
  if σ (Sum.inl s) then 1 else 0

open Classical in
/-- The clause of `φ` charged with the clause `k` of `ψ`. -/
def charge (ψ : CNFB) (σ : Var5 ψ → Bool) (k : Fin ψ.numClauses) : Cl ψ :=
  if h : HasBadSlot ψ σ k then
    if σ (Sum.inr (Sum.inl (h.choose, badCopy ψ σ h.choose))) then
      -- the padding dummy is `1`, so the cycle clause itself fails
      Sum.inr (Sum.inl (h.choose, badCopy ψ σ h.choose))
    else
      -- the padding dummy is `0`, so the forcing clause of the matching sign pattern fails
      Sum.inr (Sum.inr (Sum.inl (h.choose, badCopy ψ σ h.choose,
        (!σ (Sum.inr (Sum.inr (h.choose, badCopy ψ σ h.choose, 0))),
         !σ (Sum.inr (Sum.inr (h.choose, badCopy ψ σ h.choose, 1)))))))
  else Sum.inl (k, 0)

/-! ## The charge lands on an unsatisfied clause -/

theorem cycClause_val_zero (ψ : CNFB) (σ : Var5 ψ → Bool) (s : Slot ψ) :
    (cycClause ψ s (badCopy ψ σ s)).val 0 = !σ (Sum.inl s) := by
  rcases Bool.eq_false_or_eq_true (σ (Sum.inl s)) with h | h <;> simp [cycClause, badCopy, h]

theorem cycClause_val_one (ψ : CNFB) (σ : Var5 ψ → Bool) (s : Slot ψ) :
    (cycClause ψ s (badCopy ψ σ s)).val 1 = σ (Sum.inl s) := by
  rcases Bool.eq_false_or_eq_true (σ (Sum.inl s)) with h | h <;> simp [cycClause, badCopy, h]

/-- The clause charged with an unsatisfied clause of `ψ` is unsatisfied in `φ`. -/
theorem charge_unsat (ψ : CNFB) (σ : Var5 ψ → Bool) {k : Fin ψ.numClauses}
    (hk : ¬ ψ.ClauseSat (descend ψ σ) k) : ¬ (clauseOf ψ (charge ψ σ k)).Sat σ := by
  classical
  by_cases h : HasBadSlot ψ σ k
  · obtain ⟨-, hne⟩ := h.choose_spec
    rw [charge, dite_cond_eq_true (by simpa using h)]
    by_cases hy : σ (Sum.inr (Sum.inl (h.choose, badCopy ψ σ h.choose))) = true
    · rw [if_pos hy]
      rintro ⟨i, hi⟩
      revert hi
      fin_cases i <;>
        cases hb : σ (Sum.inl h.choose) <;>
        cases hb' : σ (Sum.inl (nextSlot ψ h.choose)) <;>
        simp_all [clauseOf, cycClause, badCopy]
    · rw [if_neg hy]
      rintro ⟨i, hi⟩
      revert hi
      simp only [Bool.not_eq_true] at hy
      fin_cases i <;>
        cases hz : σ (Sum.inr (Sum.inr (h.choose, badCopy ψ σ h.choose, 0))) <;>
        cases hz' : σ (Sum.inr (Sum.inr (h.choose, badCopy ψ σ h.choose, 1))) <;>
        simp_all [clauseOf, forceClause]
  · rw [charge, dite_cond_eq_false (by simpa using h)]
    rintro ⟨i, hi⟩
    simp only [clauseOf, origClause] at hi
    refine h ?_
    obtain ⟨r, hr, hrv⟩ := descend_spec ψ σ (mkSlot ψ k i 0)
    have hne : σ (Sum.inl r) ≠ σ (Sum.inl (mkSlot ψ k i 0)) := by
      rw [← hrv, slotVar_mkSlot, hi]
      intro hcon
      exact hk ⟨i, hcon⟩
    obtain ⟨u, hu, hune⟩ :=
      exists_slot_ne_nextSlot ψ (fun t => σ (Sum.inl t)) (by rw [hr]) hne
    exact ⟨u, ⟨i, by rw [hu, hr, slotVar_mkSlot]⟩, hune⟩

/-! ## The charge is at most `B`-to-one -/

/-- The slot a cycle or forcing target refers to. -/
def targetSlot (ψ : CNFB) : Cl ψ → Option (Slot ψ)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl (s, _)) => some s
  | Sum.inr (Sum.inr (Sum.inl (s, _, _))) => some s
  | Sum.inr (Sum.inr (Sum.inr _)) => none

/-- Either the charge is `ψ`'s own clause — which pins `k` down — or it refers to a slot carrying
one of the clause's variables. -/
theorem charge_dichotomy (ψ : CNFB) (σ : Var5 ψ → Bool) (k : Fin ψ.numClauses) :
    charge ψ σ k = Sum.inl (k, 0) ∨
      ∃ s, targetSlot ψ (charge ψ σ k) = some s ∧ ∃ i, ψ.var k i = slotVar ψ s := by
  classical
  by_cases h : HasBadSlot ψ σ k
  · refine Or.inr ⟨h.choose, ?_, h.choose_spec.1⟩
    rw [charge, dite_cond_eq_true (by simpa using h)]
    by_cases hy : σ (Sum.inr (Sum.inl (h.choose, badCopy ψ σ h.choose))) = true
    · rw [if_pos hy]; rfl
    · rw [if_neg hy]; rfl
  · exact Or.inl (by rw [charge, dite_cond_eq_false (by simpa using h)])

set_option maxSynthPendingDepth 2 in
theorem charge_fibre_card (ψ : CNFB) {B : ℕ} (hB : ψ.BoundedOcc B) (hB1 : 1 ≤ B)
    (σ : Var5 ψ → Bool) (c : Cl ψ) :
    (Finset.univ.filter fun k => charge ψ σ k = c).card ≤ B := by
  classical
  rcases h : targetSlot ψ c with _ | s
  · -- no slot: only `k` itself can charge here
    refine le_trans (Finset.card_le_one.mpr ?_) hB1
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' : charge ψ σ a = Sum.inl (a, 0) := by
      rcases charge_dichotomy ψ σ a with h' | ⟨s, hs, -⟩
      · exact h'
      · rw [ha, h] at hs; exact absurd hs (by simp)
    have hb' : charge ψ σ b = Sum.inl (b, 0) := by
      rcases charge_dichotomy ψ σ b with h' | ⟨s, hs, -⟩
      · exact h'
      · rw [hb, h] at hs; exact absurd hs (by simp)
    have : (Sum.inl (a, 0) : Cl ψ) = Sum.inl (b, 0) := by rw [← ha', ← hb', ha, hb]
    simpa using this
  · -- a slot: only clauses containing that slot's source variable can charge here
    have hvar : ∀ k ∈ Finset.univ.filter fun k => charge ψ σ k = c,
        ∃ i, ψ.var k i = slotVar ψ s := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases charge_dichotomy ψ σ k with h' | ⟨s', hs', hi⟩
      · rw [hk] at h'
        rw [h'] at h
        simp [targetSlot] at h
      · rw [hk] at hs'
        rw [h] at hs'
        obtain rfl : s' = s := by simpa using hs'.symm
        exact hi
    set pick : Fin ψ.numClauses → Fin 3 := fun k =>
      if hk : ∃ i, ψ.var k i = slotVar ψ s then hk.choose else 0 with hpick
    refine le_trans (Finset.card_le_card_of_injOn (fun k => (k, pick k)) ?_ ?_)
      (hB (slotVar ψ s))
    · intro k hk
      have hex : ∃ i, ψ.var k i = slotVar ψ s := hvar k (by simpa using hk)
      simp only [Finset.mem_coe, CNFB.mem_occ]
      have : pick k = hex.choose := by simp [hpick, hex]
      simpa [this] using hex.choose_spec
    · intro a _ b _ hab
      simpa using congrArg Prod.fst hab

/-! ## Property (4) -/

/-- The counting form of property (4): for an assignment `σ` of `reduce ψ`, the assignment
`descend ψ σ` of `ψ` leaves at most `B` times as many clauses unsatisfied as `σ` does. -/
theorem unsatCount_reduce (ψ : CNFB) {B : ℕ} (hB : ψ.BoundedOcc B) (hB1 : 1 ≤ B)
    (σ : Var5 ψ → Bool) :
    ψ.unsatCount (descend ψ σ) ≤ B * unsatCount (reduce ψ) σ := by
  classical
  rw [reduce, unsatCount_ofIndexed]
  simp only [CNFB.unsatCount]
  refine Finset.card_le_mul_card_image_of_maps_to (f := charge ψ σ) ?_ B ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact charge_unsat ψ σ hk
  · intro c _
    refine le_trans (Finset.card_le_card ?_) (charge_fibre_card ψ hB hB1 σ c)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2

/-- Property (4): the unsatisfied fraction of `descend ψ σ` in `ψ` is at most `70 B` times that
of `σ` in `reduce ψ`. -/
theorem unsatFracAt_reduce (ψ : CNFB) {B : ℕ} (hB : ψ.BoundedOcc B) (hB1 : 1 ≤ B)
    (σ : Var5 ψ → Bool) :
    ψ.unsatFrac (descend ψ σ) ≤ 70 * B * unsatFracAt (reduce ψ) σ := by
  rcases Nat.eq_zero_or_pos ψ.numClauses with hm | hm
  · simp [CNFB.unsatFrac, unsatFracAt, numClauses_reduce, hm]
  · have hmR : (0 : ℝ) < ψ.numClauses := by exact_mod_cast hm
    have hcR : (ψ.unsatCount (descend ψ σ) : ℝ) ≤ (B : ℝ) * (unsatCount (reduce ψ) σ : ℝ) := by
      exact_mod_cast unsatCount_reduce ψ hB hB1 σ
    rw [CNFB.unsatFrac, unsatFracAt, numClauses_reduce]
    push_cast
    rw [div_le_iff₀ hmR]
    have hrw : (70 : ℝ) * B * ((unsatCount (reduce ψ) σ : ℝ) / (70 * ψ.numClauses))
        * ψ.numClauses = (B : ℝ) * (unsatCount (reduce ψ) σ : ℝ) := by
      field_simp
    rw [hrw]
    exact hcR

/-- **Property (4), in the form the gap transfer uses.**  If no assignment of `ψ` leaves fewer
than a `δ`-fraction of clauses unsatisfied, then no assignment of `φ` leaves fewer than a
`δ / (70 B)`-fraction unsatisfied. -/
theorem unsatFracAt_reduce_ge (ψ : CNFB) {B : ℕ} (hB : ψ.BoundedOcc B) (hB1 : 1 ≤ B) {δ : ℝ}
    (hδ : ∀ τ, δ ≤ ψ.unsatFrac τ) (σ : Var5 ψ → Bool) :
    δ / (70 * B) ≤ unsatFracAt (reduce ψ) σ := by
  have hpos : (0 : ℝ) < 70 * B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    linarith
  rw [div_le_iff₀ hpos]
  calc δ ≤ ψ.unsatFrac (descend ψ σ) := hδ _
    _ ≤ 70 * B * unsatFracAt (reduce ψ) σ := unsatFracAt_reduce ψ hB hB1 σ
    _ = unsatFracAt (reduce ψ) σ * (70 * B) := by ring

end Hardness.Feige
