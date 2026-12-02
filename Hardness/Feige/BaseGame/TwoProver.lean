import Hardness.HastadKhot.TwoProver

/-!
# Feige §2.2: the two-prover proof system for MAX 3SAT-5, and Proposition 2.2.1

Reference: Uriel Feige, *A threshold of `ln n` for approximating set cover*, J. ACM **45**(4):
634–652, 1998, §2.2.

> **Proposition 2.2.1.**  Let `φ` be a 3CNF-5 formula and let `ε` be the fraction of unsatisfied
> clauses in the assignment to the variables that satisfies the largest number of clauses.  Then
> under the optimal strategy of the provers, the verifier in the above two-prover proof system
> accepts with probability `(1 - ε/3)`.

## The game, and the upper bound

The game is `Hardness.HastadKhot.twoProverGame`, the verifier of Håstad–Khot §2.2, which is
Feige's verifier: a uniformly random clause to `P₁`, a uniformly random variable of that clause
to `P₂`, acceptance iff `P₁`'s three bits satisfy the clause and `P₂`'s bit agrees with them.
(Feige's clause check is encoded in the projection by `Clause3.repair`, which is the identity on
clause-satisfying answers and sends every other answer to a satisfying one; so `P₁`'s effective
answer set is exactly the seven satisfying assignments of the clause.)

The upper half of Proposition 2.2.1 is `Hardness.HastadKhot.twoProverGame_value_le`:
`(∀ τ, φ.satFrac τ ≤ c) → value ≤ (2 + c)/3`.  Since `ε = 1 - c` at the optimal `c`,
`(2 + c)/3 = 1 - ε/3`, which is Feige's first paragraph with the sharp constant.

## Main definitions and results

* `clauseAnswer` / `feigeStrategy`: Feige's optimal prover pair. `P₂` plays a best assignment
  `χ`, and `P₁` plays `χ` restricted to the clause, except that on a clause `χ` does not satisfy
  it flips exactly one variable (position `0`) to the value the clause wants;
* `winProb_feigeStrategy`: the exact acceptance probability of that pair,
  `(2 + φ.satFrac χ)/3`. This is the lower half of Proposition 2.2.1, as an identity;
* `maxSatFrac`, `unsatFrac`: `ε` defined as `1 - max_τ satFrac τ`, so that the statement
  quantifies over assignments instead of taking the gap as a hypothesis;
* `twoProverGame_value_eq_one_sub_unsatFrac`: Proposition 2.2.1,
  `(twoProverGame φ).value = 1 - φ.unsatFrac / 3`.

Proposition 2.2.1 needs none of the 3CNF-5 regularity (five occurrences per variable, `5n/3`
clauses); it needs only that every clause has exactly three distinct variables, which is
`Hardness.HastadKhot.Clause3`.  `IsThreeCNF5` below defines the regularity, which holds for the
explicit formula `threeCNF5Example`, and `twoProverGame_value_eq_of_isThreeCNF5` states the
proposition as printed, for 3CNF-5 formulas.
-/

namespace Hardness.Feige

open Games HastadKhot
open scoped BigOperators

noncomputable section

variable {Var : Type*}

/-! ## Feige's optimal strategy

"A strategy that guarantees acceptance probability of at least `(1 - ε/3)` is to let `χ` be an
assignment that satisfies a `(1 - ε)`-fraction of the clauses, and to have the first prover set
exactly one variable differently from `χ` for clauses not satisfied by `χ`." -/

/-- **`P₁`'s answer on one clause.**  Play `χ` if `χ` already satisfies the clause; otherwise play
`χ` with position `0` flipped to the value that makes the clause's first literal true.  In the
second case exactly one of the three positions differs from `χ`, which is Feige's "set exactly one
variable differently". -/
def clauseAnswer (C : Clause3 Var) (χ : Var → Bool) : Fin 3 → Bool :=
  fun i => if C.Sat χ then χ (C.var i) else if i = 0 then C.val 0 else χ (C.var i)

/-- The answer always passes the **clause check**: it satisfies the clause. -/
theorem satBy_clauseAnswer (C : Clause3 Var) (χ : Var → Bool) :
    C.SatBy (clauseAnswer C χ) := by
  by_cases h : C.Sat χ
  · obtain ⟨i, hi⟩ := id h
    refine ⟨i, ?_⟩
    simp only [clauseAnswer, ite_eq_left h]
    exact hi
  · exact ⟨0, by simp [clauseAnswer, h]⟩

/-- Consequently the verifier's repair map fixes `clauseAnswer C χ`. -/
@[simp]
theorem repair_clauseAnswer (C : Clause3 Var) (χ : Var → Bool) :
    C.repair (clauseAnswer C χ) = clauseAnswer C χ :=
  C.repair_of_satBy (satBy_clauseAnswer C χ)

/-- **The consistency check, position by position.**  On a clause `χ` satisfies, `P₁` answers `χ`
and every position agrees.  On a clause `χ` does not satisfy, exactly position `0` disagrees. -/
theorem agree_iff (C : Clause3 Var) (χ : Var → Bool) (i : Fin 3) :
    χ (C.var i) = C.repair (clauseAnswer C χ) i ↔ (C.Sat χ ∨ i ≠ 0) := by
  rw [repair_clauseAnswer]
  by_cases h : C.Sat χ
  · have hval : clauseAnswer C χ i = χ (C.var i) := by simp [clauseAnswer, h]
    rw [hval]
    exact iff_of_true rfl (Or.inl h)
  · by_cases hi : i = 0
    · subst hi
      have hval : clauseAnswer C χ 0 = C.val 0 := by simp [clauseAnswer, h]
      rw [hval]
      refine iff_of_false (fun hc => h ⟨0, hc⟩) ?_
      simp [h]
    · have hval : clauseAnswer C χ i = χ (C.var i) := by simp [clauseAnswer, h, hi]
      rw [hval]
      exact iff_of_true rfl (Or.inr hi)

/-! ## The exact count

On a clause satisfied by `χ` all three of the equally likely positions accept; on any other clause
exactly two of the three accept.  So the accepted (clause, position) pairs number exactly
`2·numClauses + (number of clauses satisfied by χ)` — the same expression that
`Hardness.HastadKhot.twoProverGame_card_accept_le` bounds from above for an arbitrary strategy, now
attained with equality. -/

/-- The row count: three accepting positions on a satisfied clause, two otherwise. -/
theorem card_row (C : Clause3 Var) (χ : Var → Bool) :
    (Finset.univ.filter fun i : Fin 3 => χ (C.var i) = C.repair (clauseAnswer C χ) i).card
      = 2 + (if C.Sat χ then 1 else 0) := by
  classical
  by_cases h : C.Sat χ
  · rw [ite_eq_left h]
    have hall : (Finset.univ.filter fun i : Fin 3 =>
        χ (C.var i) = C.repair (clauseAnswer C χ) i) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => (agree_iff C χ i).2 (Or.inl h)
    rw [hall, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right h]
    have hset : (Finset.univ.filter fun i : Fin 3 =>
        χ (C.var i) = C.repair (clauseAnswer C χ) i) = Finset.univ.erase 0 := by
      ext i
      rw [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨-, hi⟩
        exact ⟨((agree_iff C χ i).1 hi).resolve_left h, Finset.mem_univ i⟩
      · rintro ⟨hi, -⟩
        exact ⟨Finset.mem_univ i, (agree_iff C χ i).2 (Or.inr hi)⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **The `§2.2` count, with equality.**  Feige's strategy is accepted on exactly
`2·numClauses + |{k : χ satisfies clause k}|` of the `3·numClauses` (clause, position) pairs. -/
theorem card_accept_feige (φ : CNF3 Var) (χ : Var → Bool) :
    (Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
        χ ((φ.clause p.1).var p.2)
          = (φ.clause p.1).repair (clauseAnswer (φ.clause p.1) χ) p.2).card
      = 2 * φ.numClauses + (Finset.univ.filter fun k => (φ.clause k).Sat χ).card := by
  classical
  have hsplit : (Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
        χ ((φ.clause p.1).var p.2)
          = (φ.clause p.1).repair (clauseAnswer (φ.clause p.1) χ) p.2).card
      = ∑ k : Fin φ.numClauses, (Finset.univ.filter fun i : Fin 3 =>
          χ ((φ.clause k).var i) = (φ.clause k).repair (clauseAnswer (φ.clause k) χ) i).card := by
    simp [Finset.card_filter, Fintype.sum_prod_type, -Finset.sum_boole]
  rw [hsplit, Finset.sum_congr rfl fun k _ => card_row (φ.clause k) χ, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.card_filter]
  omega

/-! ## The acceptance probability of Feige's strategy -/

/-- **Feige's optimal prover pair.**  `P₂` plays the assignment `χ`; `P₁` plays `clauseAnswer`. -/
def feigeStrategy (φ : CNF3 Var) (χ : Var → Bool) :
    Strategy Var (Fin φ.numClauses) Bool (Fin 3 → Bool) :=
  (χ, fun k => clauseAnswer (φ.clause k) χ)

theorem satFrac_nonneg (φ : CNF3 Var) (τ : Var → Bool) : 0 ≤ φ.satFrac τ := by
  rw [CNF3.satFrac]
  positivity

theorem satFrac_le_one (φ : CNF3 Var) [NeZero φ.numClauses] (τ : Var → Bool) :
    φ.satFrac τ ≤ 1 := by
  have hn : (0 : ℝ) < φ.numClauses := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne φ.numClauses)
  rw [CNF3.satFrac, div_le_one hn]
  calc ((Finset.univ.filter fun k => (φ.clause k).Sat τ).card : ℝ)
      ≤ ((Finset.univ : Finset (Fin φ.numClauses)).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = φ.numClauses := by rw [Finset.card_univ, Fintype.card_fin]

variable [Fintype Var] [DecidableEq Var]

omit [DecidableEq Var] in
/-- **The lower half of Proposition 2.2.1, as an identity.**  Feige's pair makes the verifier
accept with probability *exactly* `(2 + satFrac χ)/3`.

Writing `ε_χ := 1 - satFrac χ` for the fraction of clauses `χ` fails, this is `1 - ε_χ/3`. -/
theorem winProb_feigeStrategy (φ : CNF3 Var) [NeZero φ.numClauses] (χ : Var → Bool) :
    (twoProverGame φ).winProb (feigeStrategy φ χ) = (2 + φ.satFrac χ) / 3 := by
  classical
  have hn : (0 : ℝ) < φ.numClauses := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne φ.numClauses)
  rw [twoProverGame_winProb_eq φ (feigeStrategy φ χ)]
  have hcard : ((Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
        (feigeStrategy φ χ).1 ((φ.clause p.1).var p.2)
          = (φ.clause p.1).repair ((feigeStrategy φ χ).2 p.1) p.2).card : ℝ)
      = 2 * φ.numClauses + ((Finset.univ.filter fun k => (φ.clause k).Sat χ).card : ℝ) := by
    exact_mod_cast card_accept_feige φ χ
  rw [hcard, CNF3.satFrac]
  field_simp

omit [DecidableEq Var] in
/-- For every assignment `χ`, the value of the game is at least `(2 + φ.satFrac χ) / 3`. -/
theorem le_value_twoProverGame (φ : CNF3 Var) [NeZero φ.numClauses] (χ : Var → Bool) :
    (2 + φ.satFrac χ) / 3 ≤ (twoProverGame φ).value := by
  rw [← winProb_feigeStrategy φ χ]
  exact (twoProverGame φ).strategyValue_le_value _

/-! ## `ε`: the unsatisfied fraction of a best assignment -/

/-- The largest fraction of clauses simultaneously satisfiable. -/
def maxSatFrac (φ : CNF3 Var) : ℝ :=
  (Finset.univ : Finset (Var → Bool)).sup' Finset.univ_nonempty φ.satFrac

theorem satFrac_le_maxSatFrac (φ : CNF3 Var) (τ : Var → Bool) :
    φ.satFrac τ ≤ maxSatFrac φ :=
  Finset.le_sup' _ (Finset.mem_univ τ)

theorem exists_satFrac_eq_maxSatFrac (φ : CNF3 Var) :
    ∃ τ : Var → Bool, φ.satFrac τ = maxSatFrac φ := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty) φ.satFrac
  exact ⟨τ, hτ.symm⟩

/-- **Feige's `ε`**: "the fraction of unsatisfied clauses in the assignment to the variables that
satisfies the largest number of clauses". -/
def unsatFrac (φ : CNF3 Var) : ℝ := 1 - maxSatFrac φ

theorem maxSatFrac_nonneg (φ : CNF3 Var) : 0 ≤ maxSatFrac φ :=
  le_trans (satFrac_nonneg φ (fun _ => false)) (satFrac_le_maxSatFrac φ _)

theorem maxSatFrac_le_one (φ : CNF3 Var) [NeZero φ.numClauses] : maxSatFrac φ ≤ 1 := by
  obtain ⟨τ, hτ⟩ := exists_satFrac_eq_maxSatFrac φ
  rw [← hτ]
  exact satFrac_le_one φ τ

theorem unsatFrac_nonneg (φ : CNF3 Var) [NeZero φ.numClauses] : 0 ≤ unsatFrac φ := by
  have := maxSatFrac_le_one φ; unfold unsatFrac; linarith

theorem unsatFrac_le_one (φ : CNF3 Var) : unsatFrac φ ≤ 1 := by
  have := maxSatFrac_nonneg φ; unfold unsatFrac; linarith

/-! ## Proposition 2.2.1 -/

/-- **Proposition 2.2.1 (Feige 1998, §2.2).**  For a 3CNF formula `φ` whose clauses have three
distinct variables each, with `ε` the fraction of clauses left unsatisfied by a best assignment,
the optimal provers make the one-round two-prover verifier accept with probability **exactly**
`1 - ε/3`.

The two halves:

* `≤` is `Hardness.HastadKhot.twoProverGame_value_le` applied at `c = maxSatFrac φ`: `P₂`'s strategy
  *is* an assignment `χ`, a clause unsatisfied by `χ` (probability at least `ε`) forces `P₁` to
  differ from `χ` somewhere in order to pass the clause check, and the verifier reads that position
  with probability `1/3`;
* `≥` is `winProb_feigeStrategy`: play a best assignment on both sides, flipping exactly one
  variable per unsatisfied clause. -/
theorem twoProverGame_value_eq_one_sub_unsatFrac (φ : CNF3 Var) [NeZero φ.numClauses] :
    (twoProverGame φ).value = 1 - unsatFrac φ / 3 := by
  obtain ⟨τ, hτ⟩ := exists_satFrac_eq_maxSatFrac φ
  have hle : (twoProverGame φ).value ≤ (2 + maxSatFrac φ) / 3 :=
    twoProverGame_value_le φ (satFrac_le_maxSatFrac φ)
  have hge : (2 + maxSatFrac φ) / 3 ≤ (twoProverGame φ).value := by
    rw [← hτ]; exact le_value_twoProverGame φ τ
  have : (twoProverGame φ).value = (2 + maxSatFrac φ) / 3 := le_antisymm hle hge
  rw [this, unsatFrac]
  ring

/-- Proposition 2.2.1 in the form "accepts with probability `1 - ε/3`", with `ε` named. -/
theorem exists_unsatFrac_value_eq (φ : CNF3 Var) [NeZero φ.numClauses] :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧
      (∀ τ : Var → Bool, 1 - φ.satFrac τ ≥ ε) ∧
      (∃ τ : Var → Bool, 1 - φ.satFrac τ = ε) ∧
      (twoProverGame φ).value = 1 - ε / 3 :=
  ⟨unsatFrac φ, unsatFrac_nonneg φ, unsatFrac_le_one φ,
    fun τ => by have := satFrac_le_maxSatFrac φ τ; unfold unsatFrac; linarith,
    (by
      obtain ⟨τ, hτ⟩ := exists_satFrac_eq_maxSatFrac φ
      exact ⟨τ, by rw [hτ, unsatFrac]⟩),
    twoProverGame_value_eq_one_sub_unsatFrac φ⟩

/-! ### Consistency checks on the statement -/

/-- A satisfiable formula has `unsatFrac φ = 0`. -/
theorem unsatFrac_eq_zero_of_satisfiable (φ : CNF3 Var) [NeZero φ.numClauses]
    {τ : Var → Bool} (hτ : φ.SatBy τ) : unsatFrac φ = 0 := by
  have hone : φ.satFrac τ = 1 := by
    have hn : (0 : ℝ) < φ.numClauses := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne φ.numClauses)
    rw [CNF3.satFrac, div_eq_one_iff_eq (ne_of_gt hn)]
    rw [Finset.filter_true_of_mem fun k _ => hτ k, Finset.card_univ, Fintype.card_fin]
  have h1 : (1 : ℝ) ≤ maxSatFrac φ := hone ▸ satFrac_le_maxSatFrac φ τ
  have h2 := maxSatFrac_le_one φ
  unfold unsatFrac; linarith

/-- The `ε = 0` case of Proposition 2.2.1 recovers perfect completeness,
`Hardness.HastadKhot.twoProverGame_value_eq_one`. -/
theorem value_eq_one_of_satisfiable' (φ : CNF3 Var) [NeZero φ.numClauses]
    {τ : Var → Bool} (hτ : φ.SatBy τ) : (twoProverGame φ).value = 1 := by
  rw [twoProverGame_value_eq_one_sub_unsatFrac φ, unsatFrac_eq_zero_of_satisfiable φ hτ]
  norm_num

end

/-! ## 3CNF-5 formulas

Feige's §2.1: "a CNF formula with `n` variables and `5n/3` clauses, in which every clause contains
exactly three literals, every variable appears in exactly five clauses, and a variable does not
appear in a clause more than once."

The last two words of that sentence are `Clause3.var_inj`, and "exactly three literals" is
`Clause3` itself; `IsThreeCNF5` records the two counting conditions.  Proposition 2.2.1 does not
use them — see `twoProverGame_value_eq_of_isThreeCNF5`. -/

/-- The occurrences of a variable: the clauses in which it appears. -/
def occurrences [Fintype Var] [DecidableEq Var] (φ : CNF3 Var) (x : Var) :
    Finset (Fin φ.numClauses) :=
  Finset.univ.filter fun k => ∃ i, (φ.clause k).var i = x

/-- **3CNF-5**: `5n/3` clauses on `n` variables, each variable in exactly five clauses. -/
def IsThreeCNF5 [Fintype Var] [DecidableEq Var] (φ : CNF3 Var) : Prop :=
  3 * φ.numClauses = 5 * Fintype.card Var ∧ ∀ x : Var, (occurrences φ x).card = 5

/-- Proposition 2.2.1 as printed, for 3CNF-5 formulas. The regularity hypothesis is not used
in the proof; it is stated so that the hypotheses match Feige's, and `threeCNF5Example` shows it
is satisfiable. -/
theorem twoProverGame_value_eq_of_isThreeCNF5 [Fintype Var] [DecidableEq Var] (φ : CNF3 Var)
    [NeZero φ.numClauses] (_h : IsThreeCNF5 φ) :
    (twoProverGame φ).value = 1 - unsatFrac φ / 3 :=
  twoProverGame_value_eq_one_sub_unsatFrac φ

/-! ### Example: a 3CNF-5 formula

Three variables and five clauses (`3 · 5 = 5 · 3`), each clause containing all three variables, so
each variable occurs in exactly five clauses. -/

/-- Five clauses on `Fin 3`, each containing all three variables in order. -/
def threeCNF5Example : CNF3 (Fin 3) where
  numClauses := 5
  clause := fun k => ⟨id, fun i => decide (k.val ≤ i.val), Function.injective_id⟩

instance : NeZero threeCNF5Example.numClauses := ⟨by decide⟩

theorem threeCNF5Example_isThreeCNF5 : IsThreeCNF5 threeCNF5Example := by
  constructor
  · decide
  · decide

/-- `threeCNF5Example` is satisfiable — by `(false, true, true)`. -/
theorem threeCNF5Example_satBy :
    threeCNF5Example.SatBy (fun i : Fin 3 => decide (i.val ≠ 0)) := by
  intro k; revert k; decide

/-- Proposition 2.2.1 on the 3CNF-5 example: here `ε = 0`, and the value is `1`, matching
`Hardness.HastadKhot.twoProverGame_value_eq_one`. -/
theorem threeCNF5Example_value : (twoProverGame threeCNF5Example).value = 1 := by
  rw [twoProverGame_value_eq_of_isThreeCNF5 threeCNF5Example threeCNF5Example_isThreeCNF5,
    unsatFrac_eq_zero_of_satisfiable threeCNF5Example threeCNF5Example_satBy]
  norm_num

/-! ### Example: a formula with `ε > 0`

Eight clauses on three variables, one for each of the eight value patterns.  A clause with pattern
`v` is unsatisfied by exactly the assignment `!v`, so every assignment leaves exactly one of
the eight clauses unsatisfied: `ε = 1/8`, and Proposition 2.2.1 gives value `1 - 1/24 = 23/24`. -/

/-- Eight clauses on `Fin 3`, realising all eight value patterns. -/
def gapExample : CNF3 (Fin 3) where
  numClauses := 8
  clause := fun k => ⟨id, fun i => k.val.testBit i.val, Function.injective_id⟩

instance : NeZero gapExample.numClauses := ⟨by decide⟩

/-- Every assignment satisfies exactly seven of the eight clauses. -/
theorem gapExample_card_sat (τ : Fin 3 → Bool) :
    (Finset.univ.filter fun k => (gapExample.clause k).Sat τ).card = 7 := by
  revert τ; decide

theorem gapExample_satFrac (τ : Fin 3 → Bool) : gapExample.satFrac τ = 7 / 8 := by
  rw [CNF3.satFrac, gapExample_card_sat τ]
  norm_num [gapExample]

theorem gapExample_maxSatFrac : maxSatFrac gapExample = 7 / 8 := by
  obtain ⟨τ, hτ⟩ := exists_satFrac_eq_maxSatFrac gapExample
  rw [← hτ, gapExample_satFrac]

theorem gapExample_unsatFrac : unsatFrac gapExample = 1 / 8 := by
  rw [unsatFrac, gapExample_maxSatFrac]; norm_num

/-- Proposition 2.2.1 on the gap example: `ε = 1/8` and the game value is exactly `23/24`. -/
theorem gapExample_value : (twoProverGame gapExample).value = 23 / 24 := by
  rw [twoProverGame_value_eq_one_sub_unsatFrac gapExample, gapExample_unsatFrac]
  norm_num

end Hardness.Feige
