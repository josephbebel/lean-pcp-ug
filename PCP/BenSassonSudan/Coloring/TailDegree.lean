import PCP.BenSassonSudan.Coloring.Arithmetization

/-!
# Tail total degree of the de Bruijn coloring constraint

Definition 3 of Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate and Query Complexity*, bounds
the constraint polynomial `C` by `|H|` in its first variable and by three in the remaining
variables jointly. The second clause is a total degree taken over all but the first variable,
so it does not follow from per-variable `degreeOf` bounds. This file defines the corresponding
monomial measure and proves that the coloring constraint `bundledColoringConstraint` of
`PCP.BenSassonSudan.Coloring.Arithmetization` satisfies it.

The measure is `tailDegree m = ∑ i, m i.succ`, and `TailDegreeLE p d` asserts the bound on every
monomial of the support. The closure lemmas (sums, products, single-variable lifts, renamings
that avoid the index variable) are the operations from which `bundledColoringConstraint` is
built, so its bound (`bundledColoringConstraint_tailDegreeLE`) follows by structural induction
on that construction.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-! ## The tail degree of a monomial -/

/-- The total degree of a monomial in every variable except the first.  This is
the quantity Definition 3 bounds by three. -/
def tailDegree {n : ℕ} (m : Fin (n + 1) →₀ ℕ) : ℕ := ∑ i : Fin n, m i.succ

@[simp] theorem tailDegree_add {n : ℕ} (m m' : Fin (n + 1) →₀ ℕ) :
    tailDegree (m + m') = tailDegree m + tailDegree m' := by
  simp [tailDegree, Finset.sum_add_distrib]

theorem tailDegree_single_zero {n : ℕ} (e : ℕ) :
    tailDegree (Finsupp.single (0 : Fin (n + 1)) e) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [Finsupp.single_apply, ite_eq_right_iff]
  intro h
  exact absurd h.symm (Fin.succ_ne_zero i)

theorem tailDegree_single_succ {n : ℕ} (i : Fin n) (e : ℕ) :
    tailDegree (Finsupp.single i.succ e) = e := by
  rw [tailDegree]
  have hterm : ∀ j : Fin n,
      (Finsupp.single i.succ e) j.succ = if j = i then e else 0 := by
    intro j
    rw [Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji
      simp
    · have hne : ¬ (i.succ = j.succ) := fun h =>
        hji (Fin.succ_injective n h).symm
      simp [hne, hji]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp

/-- The sum of a monomial's exponents, split off the first variable. -/
theorem tailDegree_eq_sum_sub {n : ℕ} (m : Fin (n + 1) →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + tailDegree m := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
  rfl

/-! ## The tail-degree bound on a polynomial -/

variable {F : Type*} [CommSemiring F]

/-- Every monomial of `p` has tail degree at most `d`. -/
def TailDegreeLE {n : ℕ} (p : MvPolynomial (Fin (n + 1)) F) (d : ℕ) : Prop :=
  ∀ m ∈ p.support, tailDegree m ≤ d

theorem TailDegreeLE.mono {n : ℕ} {p : MvPolynomial (Fin (n + 1)) F} {d d' : ℕ}
    (h : TailDegreeLE p d) (hd : d ≤ d') : TailDegreeLE p d' :=
  fun m hm => (h m hm).trans hd

theorem tailDegreeLE_zero {n : ℕ} (d : ℕ) :
    TailDegreeLE (0 : MvPolynomial (Fin (n + 1)) F) d := by
  intro m hm
  simp at hm

theorem tailDegreeLE_monomial {n : ℕ} (m : Fin (n + 1) →₀ ℕ) (a : F) {d : ℕ}
    (h : tailDegree m ≤ d) :
    TailDegreeLE (MvPolynomial.monomial m a) d := by
  intro m' hm'
  have hm'' : m' = m :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  rw [hm'']
  exact h

theorem TailDegreeLE.add {n : ℕ} {p q : MvPolynomial (Fin (n + 1)) F} {d : ℕ}
    (hp : TailDegreeLE p d) (hq : TailDegreeLE q d) :
    TailDegreeLE (p + q) d := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem TailDegreeLE.sum {n : ℕ} {α : Type*} {s : Finset α}
    {f : α → MvPolynomial (Fin (n + 1)) F} {d : ℕ}
    (h : ∀ a ∈ s, TailDegreeLE (f a) d) :
    TailDegreeLE (∑ a ∈ s, f a) d := by
  classical
  intro m hm
  obtain ⟨a, ha, hma⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact h a ha m hma

theorem TailDegreeLE.mul {n : ℕ} {p q : MvPolynomial (Fin (n + 1)) F} {a b : ℕ}
    (hp : TailDegreeLE p a) (hq : TailDegreeLE q b) :
    TailDegreeLE (p * q) (a + b) := by
  classical
  intro m hm
  obtain ⟨mp, hmp, mq, hmq, hsum⟩ :=
    Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [← hsum, tailDegree_add]
  exact Nat.add_le_add (hp mp hmp) (hq mq hmq)

/-- A polynomial free of the index variable has tail degree bounded by its
total degree.  This is the bound used for renamed local rules. -/
theorem tailDegreeLE_of_degreeOf_zero_le {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) F} {d : ℕ}
    (h0 : MvPolynomial.degreeOf 0 p ≤ 0) (hd : p.totalDegree ≤ d) :
    TailDegreeLE p d := by
  intro m hm
  have hm0 : m 0 = 0 :=
    Nat.le_zero.mp (MvPolynomial.degreeOf_le_iff.mp h0 m hm)
  have htotal : (m.sum fun _ e => e) ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree hm
  rw [tailDegree_eq_sum_sub, hm0, Nat.zero_add] at htotal
  exact htotal.trans hd

/-! ## Tail degree of single-variable lifts -/

section Lift

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem liftPolynomial_eq_sum {n : ℕ} (i : Fin n) (f : Polynomial F) :
    liftPolynomial (F := F) i f =
      ∑ e ∈ f.support,
        MvPolynomial.monomial (Finsupp.single i e) (f.coeff e) := by
  rw [liftPolynomial, Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [MvPolynomial.C_mul_X_pow_eq_monomial]

omit [DecidableEq F] in
theorem tailDegreeLE_liftPolynomial_zero {n : ℕ} (f : Polynomial F) (d : ℕ) :
    TailDegreeLE (liftPolynomial (0 : Fin (n + 1)) f) d := by
  rw [liftPolynomial_eq_sum]
  refine TailDegreeLE.sum ?_
  intro e _
  exact tailDegreeLE_monomial _ _ (by rw [tailDegree_single_zero]; exact Nat.zero_le d)

omit [DecidableEq F] in
theorem tailDegreeLE_liftPolynomial_succ {n : ℕ} (i : Fin n) (f : Polynomial F)
    {d : ℕ} (hf : f.natDegree ≤ d) :
    TailDegreeLE (liftPolynomial i.succ f) d := by
  rw [liftPolynomial_eq_sum]
  refine TailDegreeLE.sum ?_
  intro e he
  refine tailDegreeLE_monomial _ _ ?_
  rw [tailDegree_single_succ]
  exact (Polynomial.le_natDegree_of_mem_supp e he).trans hf

/-! ## The tail degree of `bundledColoringConstraint` -/

/-- The Boolean tensor interpolant has total degree at most three, which is
Definition 3's bound on the assignment variables. -/
theorem localInterpolant_totalDegree_le_three (values : (Fin 3 → F) → F) :
    (localInterpolant ({0, 1} : Finset F) values).totalDegree ≤ 3 := by
  apply Finset.sup_le
  intro m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact booleanLocalInterpolant_support_totalDegree_le_three values hm

theorem localConstraintPolynomial_totalDegree_le_three
    {V : Type*} [Fintype V] (allowed : V → (Fin 3 → F) → Prop) (v : V) :
    (localConstraintPolynomial ({0, 1} : Finset F) allowed v).totalDegree ≤ 3 := by
  classical
  rw [localConstraintPolynomial]
  exact localInterpolant_totalDegree_le_three _

/-- The reflected query is the variable `Fin.succ 1` of the eleven-variable constraint. Written
this way, `tailDegreeLE_liftPolynomial_succ` applies to the color-alphabet factor. -/
theorem reflectedQuery_eq_succ : (reflectedQuery : Fin 11) = Fin.succ (1 : Fin 10) := by
  decide

/-- Definition 3's degree bound on the non-index variables for `bundledColoringConstraint`: if
every local rule has total degree at most three and the color set has at most three elements,
the constraint has tail degree at most three. The index selectors contribute nothing to the
tail, each renamed local rule contributes at most three, and the color-alphabet factor
contributes `|colorSet|`. -/
theorem bundledColoringConstraint_tailDegreeLE
    {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (localRule : V → MvPolynomial (Fin 3) F)
    (hlocal : ∀ v, (localRule v).totalDegree ≤ 3)
    (colorSet : Finset F) (hcolor : colorSet.card ≤ 3) :
    TailDegreeLE
      (bundledColoringConstraint embed ζ selectorZero selectorOne localRule colorSet)
      3 := by
  classical
  rw [bundledColoringConstraint]
  refine TailDegreeLE.add (TailDegreeLE.sum ?_) (TailDegreeLE.sum ?_)
  · intro v _
    have hrename :
        TailDegreeLE
          (MvPolynomial.rename (localQueryMap selectorZero selectorOne v)
            (localRule v)) 3 := by
      refine tailDegreeLE_of_degreeOf_zero_le
        (degreeOf_rename_le_zero_of_ne _ _
          (localQueryMap_ne_zero selectorZero selectorOne v)) ?_
      exact (MvPolynomial.totalDegree_rename_le _ _).trans (hlocal v)
    simpa using
      TailDegreeLE.mul
        (tailDegreeLE_liftPolynomial_zero
          (nodalPolynomial (coloringCarrier embed ζ) (embed v)) 0) hrename
  · intro v _
    have hvanish :
        TailDegreeLE
          (liftPolynomial (reflectedQuery : Fin 11) (vanishingPolynomial colorSet))
          3 := by
      rw [reflectedQuery_eq_succ]
      refine tailDegreeLE_liftPolynomial_succ (1 : Fin 10) _ ?_
      rw [vanishingPolynomial_natDegree]
      exact hcolor
    simpa using
      TailDegreeLE.mul
        (tailDegreeLE_liftPolynomial_zero
          (nodalPolynomial (coloringCarrier embed ζ) (ζ + embed v)) 0) hvanish

/-- The constraint `bundledColoringConstraintOfAllowed`, whose local rules are the interpolants
of the predicate `allowed` on the Boolean color alphabet `{0, 1}`, has tail degree at most
three, as Definition 3 requires. -/
theorem bundledColoringConstraintOfAllowed_tailDegreeLE
    {V : Type*} [Fintype V] [DecidableEq V]
    (embed : V → F) (ζ : F) (selectorZero selectorOne : V → Fin 8)
    (allowed : V → (Fin 3 → F) → Prop) :
    TailDegreeLE
      (bundledColoringConstraintOfAllowed embed ζ selectorZero selectorOne
        allowed ({0, 1} : Finset F)) 3 := by
  classical
  rw [bundledColoringConstraintOfAllowed]
  refine bundledColoringConstraint_tailDegreeLE embed ζ selectorZero selectorOne
    _ (fun v => localConstraintPolynomial_totalDegree_le_three allowed v) _ ?_
  exact (Finset.card_insert_le _ _).trans (by simp)

end Lift

end

end
end PCP.BenSassonSudan
