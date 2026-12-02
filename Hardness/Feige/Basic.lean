import Hardness.HastadKhot.TwoProver
import Mathlib.Tactic

/-!
# Feige §2.1: the two CNF shapes

Reference: U. Feige, *A threshold of ln n for approximating set cover*, J. ACM **45**(4):634–652,
1998, §2.1.

Feige's §2.1 has two input shapes.

* **3CNF-B** (Theorem 2.1.1): "a CNF formula with `n` variables in which every clause contains at
  most three literals, and every variable appears in a bounded number of clauses."
* **3CNF-5** (Proposition 2.1.2): "a CNF formula with `n` variables and `5n/3` clauses, in which
  every clause contains exactly three literals, every variable appears in exactly five clauses, and
  a variable does not appear in a clause more than once."

For the target shape we reuse `Hardness.HastadKhot.CNF3`, whose `Clause3` is *exactly* Feige's
clause of 3CNF-5: three literals whose variables are pairwise distinct (`Clause3.var_inj`).  The
extra conditions — every variable in exactly five clauses, `5n/3` clauses — are the predicate
`Is3CNF5` below.  The clause count is *not* an assumption: `numClauses_of_is3CNF5` derives
`3 · #clauses = 5 · #variables` from 5-regularity by double counting, so `#clauses = 5n/3` is a
theorem.

For the source shape `CNF3` cannot be reused: it forces three *distinct* variables per
clause and so cannot express a clause of one or two literals.  `CNFB` below is the source type: a
clause is three literals with **repetitions allowed**.  This loses nothing: a clause of
one or two literals is the same Boolean function as the three-literal clause obtained by repeating
one of its literals, so Theorem 2.1.1 as cited (clauses of *at most* three literals) implies
Theorem 2.1.1 over `CNFB` with the same `B` and the same `δ`.  Repetition inside a source clause is
harmless for the reduction because every occurrence is replaced by a *fresh* variable.
-/

noncomputable section

namespace Hardness.Feige

open HastadKhot
open scoped BigOperators

/-! ## A helper for building `Clause3` -/

/-- Injectivity of a map out of `Fin 3` from the three pairwise distinctness facts. -/
theorem injective_three {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) : Function.Injective f := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-! ## 3CNF-B: the source shape -/

/-- A CNF formula with exactly three literals per clause, **repetitions allowed**.

Variables are natural numbers; only finitely many occur, since there are finitely many clauses.
`sign k i = true` means the `i`-th literal of clause `k` is the positive literal on `var k i`,
`false` means the negative one; in both cases `sign k i` is the value of `var k i` that makes the
literal true, matching the convention of `Hardness.HastadKhot.Clause3.val`. -/
structure CNFB where
  /-- The number of clauses. -/
  numClauses : ℕ
  /-- The variable at each of the three positions of each clause. -/
  var : Fin numClauses → Fin 3 → ℕ
  /-- The value of that variable which makes the literal true. -/
  sign : Fin numClauses → Fin 3 → Bool

namespace CNFB

/-- The clause `k` is satisfied by `τ`. -/
def ClauseSat (ψ : CNFB) (τ : ℕ → Bool) (k : Fin ψ.numClauses) : Prop :=
  ∃ i, τ (ψ.var k i) = ψ.sign k i

instance (ψ : CNFB) (τ : ℕ → Bool) (k : Fin ψ.numClauses) : Decidable (ψ.ClauseSat τ k) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- `τ` satisfies every clause. -/
def Sat (ψ : CNFB) (τ : ℕ → Bool) : Prop := ∀ k, ψ.ClauseSat τ k

/-- `ψ` has a satisfying assignment. -/
def Satisfiable (ψ : CNFB) : Prop := ∃ τ, ψ.Sat τ

/-- The number of clauses left unsatisfied by `τ`. -/
def unsatCount (ψ : CNFB) (τ : ℕ → Bool) : ℕ :=
  (Finset.univ.filter fun k => ¬ ψ.ClauseSat τ k).card

/-- The fraction of clauses left unsatisfied by `τ`. -/
def unsatFrac (ψ : CNFB) (τ : ℕ → Bool) : ℝ := (ψ.unsatCount τ : ℝ) / ψ.numClauses

/-- The set of *slots* — (clause, position) pairs — carrying the variable `x`. -/
def occ (ψ : CNFB) (x : ℕ) : Finset (Fin ψ.numClauses × Fin 3) :=
  Finset.univ.filter fun p => ψ.var p.1 p.2 = x

/-- Every variable occupies at most `B` slots. -/
def BoundedOcc (ψ : CNFB) (B : ℕ) : Prop := ∀ x, (ψ.occ x).card ≤ B

variable {ψ : CNFB} {τ : ℕ → Bool}

theorem mem_occ {x : ℕ} {p : Fin ψ.numClauses × Fin 3} :
    p ∈ ψ.occ x ↔ ψ.var p.1 p.2 = x := by
  simp [occ]

theorem unsatCount_eq_zero_iff : ψ.unsatCount τ = 0 ↔ ψ.Sat τ := by
  simp [unsatCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Sat]

theorem unsatFrac_nonneg : 0 ≤ ψ.unsatFrac τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end CNFB

/-! ## 3CNF-5: the target shape -/

variable {Var : Type*}

/-- The set of *slots* — (clause, position) pairs — of `φ` carrying the variable `x`. -/
def occ [DecidableEq Var] (φ : CNF3 Var) (x : Var) : Finset (Fin φ.numClauses × Fin 3) :=
  Finset.univ.filter fun p => (φ.clause p.1).var p.2 = x

/-- The number of occurrences of `x` in `φ`.  Because `Clause3.var_inj` forbids a variable from
occurring twice in a clause, this is also the number of *clauses* containing `x`. -/
def occCount [DecidableEq Var] (φ : CNF3 Var) (x : Var) : ℕ := (occ φ x).card

/-- The number of clauses of `φ` left unsatisfied by `τ`. -/
def unsatCount (φ : CNF3 Var) (τ : Var → Bool) : ℕ :=
  (Finset.univ.filter fun k => ¬ (φ.clause k).Sat τ).card

/-- The fraction of clauses of `φ` left unsatisfied by `τ`.

Named `unsatFracAt` because `Hardness.Feige.unsatFrac` is the assignment-free quantity
`1 - maxSatFrac φ`, Feige's `ε`: the unsatisfied fraction of a best assignment.
`Hardness.Feige.le_unsatFrac_iff` relates the two. -/
def unsatFracAt (φ : CNF3 Var) (τ : Var → Bool) : ℝ := (unsatCount φ τ : ℝ) / φ.numClauses

theorem unsatFracAt_nonneg (φ : CNF3 Var) (τ : Var → Bool) : 0 ≤ unsatFracAt φ τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On a formula with clauses, the unsatisfied fraction is the complement of the satisfied
fraction. -/
theorem unsatFracAt_eq_one_sub_satFrac (φ : CNF3 Var) (τ : Var → Bool)
    (h : φ.numClauses ≠ 0) : unsatFracAt φ τ = 1 - φ.satFrac τ := by
  classical
  have hn : (φ.numClauses : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have hsplit : unsatCount φ τ + (Finset.univ.filter fun k => (φ.clause k).Sat τ).card
      = φ.numClauses := by
    rw [unsatCount, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  rw [unsatFracAt, CNF3.satFrac, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn]
  exact_mod_cast hsplit

theorem unsatCount_eq_zero_iff {φ : CNF3 Var} {τ : Var → Bool} :
    unsatCount φ τ = 0 ↔ φ.SatBy τ := by
  simp [unsatCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, CNF3.SatBy]

/-- **3CNF-5.**  Every variable occurs in exactly five clauses.  Together with the three distinct
variables per clause built into `Clause3`, this is Feige's 3CNF-5 shape; the clause count `5n/3` is
then forced, see `numClauses_of_is3CNF5`. -/
def Is3CNF5 [DecidableEq Var] (φ : CNF3 Var) : Prop := ∀ x, occCount φ x = 5

/-- **Double counting the slots.**  Every slot carries exactly one variable, so the occurrence
counts sum to the number of slots, `3 · #clauses`. -/
theorem sum_occCount [Fintype Var] [DecidableEq Var] (φ : CNF3 Var) :
    ∑ x, occCount φ x = 3 * φ.numClauses := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin φ.numClauses × Fin 3 => (φ.clause p.1).var p.2)
      (s := (Finset.univ : Finset (Fin φ.numClauses × Fin 3)))
      (t := (Finset.univ : Finset Var)) (by simp)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  simpa [occCount, occ, mul_comm] using h.symm

/-- **The clause count of a 3CNF-5 formula is `5n/3`.**  Not an assumption: it follows from
5-regularity by double counting. -/
theorem numClauses_of_is3CNF5 [Fintype Var] [DecidableEq Var] {φ : CNF3 Var} (h : Is3CNF5 φ) :
    3 * φ.numClauses = 5 * Fintype.card Var := by
  have hsum := sum_occCount φ
  rw [Finset.sum_congr rfl fun x _ => h x] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

end Hardness.Feige
