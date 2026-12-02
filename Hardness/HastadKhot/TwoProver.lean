import Games.Projection.Completeness
import Games.Projection.Basic
import Games.Projection.Edge.Monotonicity
import Games.Rao.Statements
import Probability.FDist.Uniform
import Mathlib.Tactic

/-!
# The two-prover protocol, Håstad–Khot §2.2

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*, §2.2
("The 2-prover protocol") and Theorem 2.1.

Given a 3-CNF formula `φ`, the *basic two-prover protocol* is:

1. `V` picks a clause `C_k` uniformly at random and a variable `x_j` of `C_k` uniformly at random;
   it sends `k` to `P₁` and `j` to `P₂`;
2. `P₂` returns a value for `x_j`, `P₁` returns values for all variables of `C_k`; `V` accepts iff
   the two values for `x_j` agree and `C_k` is satisfied.

This is a *projection game*: `P₁`'s answer determines `P₂`'s.  We therefore build it as a
`Games.ProjectionGame` — the two-prover game model of `Games`, which also
supplies the `u`-fold parallel repetition `2PP(u)` as `ProjectionGame.parallelRepeat`.

## Main results

* `twoPP_value_eq_one`: perfect completeness of `2PP(u)` on a satisfiable formula.
* `twoProverGame_value_le`: the basic protocol has value at most `(2 + c)/3` on an at most
  `c`-satisfiable formula.
* `twoPP_value_le`: Theorem 2.1, the value of `2PP(u)` is at most `d_c^u` with `d_c < 1`.

## Implementation notes

`ProjectionGame` has no room for a second acceptance condition beyond the projection, so the
requirement that `P₁`'s answer satisfy the clause is built into the projection map: `P₁`'s answer
`b : Fin 3 → Bool` is first *repaired* to a satisfying assignment of the clause (`Clause3.repair`,
the identity on satisfying answers), and the value read off is the repaired one.  Since repairing
is the identity on satisfying answers and maps every other answer to one that is satisfying, the
effective strategy space of `P₁` is exactly the set of satisfying clause assignments; this is the
protocol above.
-/

namespace Hardness.HastadKhot

open Games
open scoped BigOperators
open Probability Games.Rao

/-! ## 3-CNF formulas -/

/-- A clause of exactly three literals: three distinct variables together with, for each, the
value of that variable which makes its literal true.

The paper (§2.2) speaks of clauses "of length exactly 3" and has `P₁` return "values for all
variables appearing in `C_k`" — a function on the variable *set*.  Without distinctness
(`var_inj`) the position-indexed encoding below is weaker than that, and the soundness bound
`(2 + c)/3` is false: take `Var = Unit` and the two clauses `x = true`, `x = false`.  Every
assignment satisfies exactly one of them, so `c = 1/2`; yet for either answer `a ()` of `P₂`, `P₁`
can answer clause `0` with `(a (), true, true)` and clause `1` with `(a (), false, false)`, each
satisfying its clause while agreeing with `a` at the position `posOf ()` that the projection reads.
The value is `1 > 5/6`.  The unread duplicate positions are what break it, and `var_inj` removes
them. -/
structure Clause3 (Var : Type*) where
  /-- The variable occurring in each of the three positions. -/
  var : Fin 3 → Var
  /-- The value of that variable which makes the literal true. -/
  val : Fin 3 → Bool
  /-- The three positions carry distinct variables. -/
  var_inj : Function.Injective var

namespace Clause3

variable {Var : Type*}

/-- A *position assignment* `b : Fin 3 → Bool` satisfies the clause. -/
def SatBy (C : Clause3 Var) (b : Fin 3 → Bool) : Prop :=
  ∃ i, b i = C.val i

instance (C : Clause3 Var) : DecidablePred C.SatBy :=
  fun b => inferInstanceAs (Decidable (∃ i, b i = C.val i))

/-- The clause is satisfied by a global assignment `τ`. -/
def Sat (C : Clause3 Var) (τ : Var → Bool) : Prop :=
  C.SatBy fun i => τ (C.var i)

instance (C : Clause3 Var) (τ : Var → Bool) : Decidable (C.Sat τ) :=
  inferInstanceAs (Decidable (C.SatBy _))

theorem satBy_val (C : Clause3 Var) : C.SatBy C.val := ⟨0, rfl⟩

/-- Repair an arbitrary answer of `P₁` into one that satisfies the clause; the identity on answers
that already satisfy it. -/
def repair (C : Clause3 Var) (b : Fin 3 → Bool) : Fin 3 → Bool :=
  if C.SatBy b then b else C.val

@[simp]
theorem repair_of_satBy (C : Clause3 Var) {b : Fin 3 → Bool} (h : C.SatBy b) :
    C.repair b = b := by
  rw [repair, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem satBy_repair (C : Clause3 Var) (b : Fin 3 → Bool) : C.SatBy (C.repair b) := by
  by_cases h : C.SatBy b
  · rw [repair_of_satBy C h]; exact h
  · rw [repair, ite_eq_right_of_eq_false _ _ (eq_false h)]; exact C.satBy_val

open Probability Games.Rao
open Classical in
/-- The position of the clause at which the variable `x` occurs, and `0` if it does not occur.
By `var_inj` that position is unique when it exists. -/
noncomputable def posOf (C : Clause3 Var) (x : Var) : Fin 3 :=
  if h : ∃ i, C.var i = x then h.choose else 0

theorem var_posOf (C : Clause3 Var) {x : Var} (h : ∃ i, C.var i = x) :
    C.var (C.posOf x) = x := by
  classical
  unfold posOf
  split_ifs
  exact h.choose_spec

/-- **`posOf` inverts `var`.**  This uses distinctness: the projection reads `P₁`'s answer at the
position of the queried variable, and every position is the position of its own variable — so a
strategy for `P₁` is constrained at all three positions of a clause, not just at one canonical
representative. -/
@[simp]
theorem posOf_var (C : Clause3 Var) (i : Fin 3) : C.posOf (C.var i) = i :=
  C.var_inj (C.var_posOf ⟨i, rfl⟩)

/-- **A clause all of whose positions are read correctly is satisfied by the reader.**  If a global
assignment `τ` agrees at every position of `C` with a *repaired* answer `b`, then `τ` itself
satisfies `C` — because `C.repair b` always satisfies `C`. -/
theorem sat_of_forall_eq_repair (C : Clause3 Var) {τ : Var → Bool} {b : Fin 3 → Bool}
    (h : ∀ i, τ (C.var i) = C.repair b i) : C.Sat τ := by
  obtain ⟨i, hi⟩ := C.satBy_repair b
  exact ⟨i, (h i).trans hi⟩

end Clause3

/-- A 3-CNF formula: a finite list of 3-clauses over a variable type. -/
structure CNF3 (Var : Type*) where
  /-- The number of clauses. -/
  numClauses : ℕ
  /-- The clauses. -/
  clause : Fin numClauses → Clause3 Var

namespace CNF3

variable {Var : Type*}

/-- `τ` satisfies every clause. -/
def SatBy (φ : CNF3 Var) (τ : Var → Bool) : Prop :=
  ∀ k, (φ.clause k).Sat τ

/-- The fraction of clauses satisfied by `τ`. -/
noncomputable def satFrac (φ : CNF3 Var) (τ : Var → Bool) : ℝ :=
  ((Finset.univ.filter fun k => (φ.clause k).Sat τ).card : ℝ) / φ.numClauses

end CNF3

/-! ## The basic two-prover protocol as a projection game -/

section Game

variable {Var : Type*} [Fintype Var] [DecidableEq Var]

/-- The verifier's question distribution: pick a clause and a position in it uniformly at random,
send the clause index to `P₁` and the variable in that position to `P₂`. -/
noncomputable def questionDist (φ : CNF3 Var) [NeZero φ.numClauses] :
    FDist (Var × Fin φ.numClauses) :=
  (Probability.FDist.uniform (Fin φ.numClauses × Fin 3)).map fun p => ((φ.clause p.1).var p.2, p.1)

/-- **The basic two-prover protocol of Håstad–Khot §2.2**, as a projection game: `P₂` receives a
variable and answers a `Bool`; `P₁` receives a clause index and answers an assignment to the three
positions of that clause; the verifier accepts iff `P₂`'s bit is the value that `P₁`'s (repaired,
hence clause-satisfying) answer gives to that variable. -/
noncomputable def twoProverGame (φ : CNF3 Var) [NeZero φ.numClauses] :
    ProjectionGame Var (Fin φ.numClauses) Bool (Fin 3 → Bool) where
  q := questionDist φ
  proj := fun x y b => (φ.clause y).repair b ((φ.clause y).posOf x)

/-- **2PP(u)**: the `u`-fold parallel repetition of the basic two-prover protocol. -/
noncomputable def twoPP (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ) :
    ProjectionGame (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
      (Fin u → (Fin 3 → Bool)) :=
  (twoProverGame φ).parallelRepeat u

/-- The honest strategy read off a satisfying assignment. -/
noncomputable def honestStrategy (φ : CNF3 Var) (τ : Var → Bool) :
    Strategy Var (Fin φ.numClauses) Bool (Fin 3 → Bool) :=
  (τ, fun k i => τ ((φ.clause k).var i))

omit [DecidableEq Var] in
/-- **Perfect completeness of the two-prover protocol.**  If `τ` satisfies `φ`, the honest strategy
makes the verifier accept with probability `1`. -/
theorem twoProverGame_winProb_honest (φ : CNF3 Var) [NeZero φ.numClauses]
    {τ : Var → Bool} (hτ : φ.SatBy τ) :
    (twoProverGame φ).winProb (honestStrategy φ τ) = 1 := by
  classical
  have hpoint : ∀ p : Fin φ.numClauses × Fin 3,
      (twoProverGame φ).wins ((φ.clause p.1).var p.2) p.1
        ((honestStrategy φ τ).1 ((φ.clause p.1).var p.2))
        ((honestStrategy φ τ).2 p.1) := by
    intro p
    obtain ⟨k, i⟩ := p
    show τ ((φ.clause k).var i)
        = (φ.clause k).repair (fun j => τ ((φ.clause k).var j))
            ((φ.clause k).posOf ((φ.clause k).var i))
    rw [Clause3.repair_of_satBy _ (hτ k)]
    exact congrArg τ ((φ.clause k).var_posOf ⟨i, rfl⟩).symm
  have hq : (twoProverGame φ).q
      = (Probability.FDist.uniform (Fin φ.numClauses × Fin 3)).map
          fun p => ((φ.clause p.1).var p.2, p.1) := rfl
  unfold ProjectionGame.winProb
  rw [hq, Probability.FDist.prob_map_preimage]
  refine Eq.trans (FDist.prob_congr _ (F := fun _ => True) ?_) (FDist.prob_true _)
  intro p
  exact iff_of_true (hpoint p) trivial

omit [DecidableEq Var] in
/-- The value of the two-prover protocol on a satisfiable formula is `1`. -/
theorem twoProverGame_value_eq_one (φ : CNF3 Var) [NeZero φ.numClauses]
    {τ : Var → Bool} (hτ : φ.SatBy τ) :
    (twoProverGame φ).value = 1 := by
  refine le_antisymm (twoProverGame φ).value_le_one ?_
  rw [← twoProverGame_winProb_honest φ hτ]
  exact (twoProverGame φ).strategyValue_le_value _

omit [DecidableEq Var] in
/-- **Perfect completeness of `2PP(u)`.**  Repetition preserves completeness — play the honest
strategy independently in every coordinate — so on a satisfiable formula the verifier of the
`u`-fold protocol can still be made to accept always. -/
theorem twoPP_value_eq_one (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    {τ : Var → Bool} (hτ : φ.SatBy τ) :
    (twoPP φ u).value = 1 := by
  refine le_antisymm (twoPP φ u).value_le_one ?_
  have h := ProjectionGame.value_pow_le_parallelRepeat_value (twoProverGame φ) u
  rw [twoProverGame_value_eq_one φ hτ, one_pow] at h
  exact h

/-! ### The counting core of the soundness bound -/

/-- **The counting core.**  Fix a predicate `E` on (clause, position) pairs and call a clause `k`
*good* when `E k i` holds at all three positions `i`.  Then `E` holds on at most `2 N + |good|` of
the `3 N` pairs: three pairs for each good clause and at most two for every other clause. -/
theorem card_filter_prod_fin3_le {N : ℕ} (E : Fin N → Fin 3 → Prop)
    [∀ k i, Decidable (E k i)] :
    (Finset.univ.filter fun p : Fin N × Fin 3 => E p.1 p.2).card
      ≤ 2 * N + (Finset.univ.filter fun k => ∀ i, E k i).card := by
  classical
  have hrow : ∀ k : Fin N,
      (Finset.univ.filter fun i : Fin 3 => E k i).card
        ≤ 2 + (if (∀ i, E k i) then 1 else 0) := by
    intro k
    by_cases hk : ∀ i, E k i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
      have hall : (Finset.univ.filter fun i : Fin 3 => E k i) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => hk i
      rw [hall, Finset.card_univ, Fintype.card_fin]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
      obtain ⟨i, hi⟩ := not_forall.mp hk
      have hsub : (Finset.univ.filter fun j : Fin 3 => E k j) ⊆ Finset.univ.erase i := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨-, hEj⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        rintro rfl
        exact hi hEj
      calc (Finset.univ.filter fun j : Fin 3 => E k j).card
          ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
        _ = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsplit : (Finset.univ.filter fun p : Fin N × Fin 3 => E p.1 p.2).card
      = ∑ k : Fin N, (Finset.univ.filter fun i : Fin 3 => E k i).card := by
    simp [Finset.card_filter, Fintype.sum_prod_type, -Finset.sum_boole]
  rw [hsplit]
  calc ∑ k : Fin N, (Finset.univ.filter fun i : Fin 3 => E k i).card
      ≤ ∑ k : Fin N, (2 + if (∀ i, E k i) then 1 else 0) :=
        Finset.sum_le_sum fun k _ => hrow k
    _ = 2 * N + (Finset.univ.filter fun k => ∀ i, E k i).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, ← Finset.card_filter]
        omega

omit [DecidableEq Var] in
/-- The verifier's acceptance event at the (clause, position) pair `(k, i)`, unfolded.

This is where `Clause3.posOf_var` — hence `Clause3.var_inj` — enters: the projection reads `P₁`'s
answer at the position `posOf x` of the queried variable `x = C.var i`, and that position *is* `i`.
So a strategy of `P₁` is constrained at all three positions of a clause. -/
theorem twoProverGame_wins_iff (φ : CNF3 Var) [NeZero φ.numClauses]
    (σ : Strategy Var (Fin φ.numClauses) Bool (Fin 3 → Bool))
    (k : Fin φ.numClauses) (i : Fin 3) :
    (twoProverGame φ).wins ((φ.clause k).var i) k (σ.1 ((φ.clause k).var i)) (σ.2 k)
      ↔ σ.1 ((φ.clause k).var i) = (φ.clause k).repair (σ.2 k) i := by
  show (σ.1 ((φ.clause k).var i)
      = (φ.clause k).repair (σ.2 k) ((φ.clause k).posOf ((φ.clause k).var i))) ↔ _
  rw [Clause3.posOf_var]

omit [DecidableEq Var] in
/-- The acceptance probability of a strategy is the fraction of the `3 · numClauses` equally likely
(clause, position) pairs at which the two provers agree. -/
theorem twoProverGame_winProb_eq (φ : CNF3 Var) [NeZero φ.numClauses]
    (σ : Strategy Var (Fin φ.numClauses) Bool (Fin 3 → Bool)) :
    (twoProverGame φ).winProb σ
      = ((Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
            σ.1 ((φ.clause p.1).var p.2) = (φ.clause p.1).repair (σ.2 p.1) p.2).card : ℝ)
          / (φ.numClauses * 3) := by
  classical
  have hq : (twoProverGame φ).q
      = (Probability.FDist.uniform (Fin φ.numClauses × Fin 3)).map
          fun p => ((φ.clause p.1).var p.2, p.1) := rfl
  unfold ProjectionGame.winProb
  rw [hq, Probability.FDist.prob_map_preimage]
  refine Eq.trans (FDist.prob_congr _
    (F := fun p : Fin φ.numClauses × Fin 3 =>
      σ.1 ((φ.clause p.1).var p.2) = (φ.clause p.1).repair (σ.2 p.1) p.2)
    (fun p => twoProverGame_wins_iff φ σ p.1 p.2)) ?_
  rw [FDist.uniform_prob_eq_average_indicator]
  simp [Finset.sum_boole, Fintype.card_prod]

omit [Fintype Var] [DecidableEq Var] in
/-- **The §2.2 count.**  The accepted (clause, position) pairs number at most `2 · numClauses` plus
the number of clauses satisfied by `P₂`'s own assignment: a clause on which `P₁`'s repaired answer
agrees with `P₂` at all three positions is satisfied by `P₂`'s assignment
(`sat_of_forall_eq_repair`), and every other clause contributes at most two of its three
positions. -/
theorem twoProverGame_card_accept_le (φ : CNF3 Var) [NeZero φ.numClauses]
    (σ : Strategy Var (Fin φ.numClauses) Bool (Fin 3 → Bool)) :
    (Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
        σ.1 ((φ.clause p.1).var p.2) = (φ.clause p.1).repair (σ.2 p.1) p.2).card
      ≤ 2 * φ.numClauses + (Finset.univ.filter fun k => (φ.clause k).Sat σ.1).card := by
  classical
  refine le_trans (card_filter_prod_fin3_le
    (fun k i => σ.1 ((φ.clause k).var i) = (φ.clause k).repair (σ.2 k) i)) ?_
  refine Nat.add_le_add_left (Finset.card_le_card ?_) _
  intro k hk
  rcases Finset.mem_filter.mp hk with ⟨-, hk'⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (φ.clause k).sat_of_forall_eq_repair hk'⟩

omit [Fintype Var] [DecidableEq Var] in
/-- The hypothesis `satFrac τ ≤ c`, read as a bound on the number of satisfied clauses. -/
theorem card_sat_le (φ : CNF3 Var) [NeZero φ.numClauses] {c : ℝ}
    (h : ∀ τ : Var → Bool, φ.satFrac τ ≤ c) (a : Var → Bool) :
    ((Finset.univ.filter fun k => (φ.clause k).Sat a).card : ℝ) ≤ c * φ.numClauses := by
  have hn : (0 : ℝ) < φ.numClauses := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne φ.numClauses)
  have ha := h a
  rw [CNF3.satFrac, div_le_iff₀ hn] at ha
  exact ha

/-- The arithmetic of the §2.2 bound: `K ≤ (2 + c) n` gives `K / (3n) ≤ (2 + c)/3`. -/
theorem div_le_of_le_two_add (n : ℝ) (K c : ℝ) (hn : 0 < n) (h : K ≤ 2 * n + c * n) :
    K / (n * 3) ≤ (2 + c) / 3 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
  nlinarith [h]

omit [DecidableEq Var] in
/-- **The §2.2 soundness bound, for a single strategy.** -/
theorem twoProverGame_winProb_le (φ : CNF3 Var) [NeZero φ.numClauses] {c : ℝ}
    (h : ∀ τ : Var → Bool, φ.satFrac τ ≤ c)
    (σ : Strategy Var (Fin φ.numClauses) Bool (Fin 3 → Bool)) :
    (twoProverGame φ).winProb σ ≤ (2 + c) / 3 := by
  classical
  have hn : (0 : ℝ) < φ.numClauses := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne φ.numClauses)
  rw [twoProverGame_winProb_eq φ σ]
  refine div_le_of_le_two_add _ _ c hn ?_
  have hcount : ((Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
        σ.1 ((φ.clause p.1).var p.2) = (φ.clause p.1).repair (σ.2 p.1) p.2).card : ℝ)
      ≤ 2 * φ.numClauses + ((Finset.univ.filter fun k => (φ.clause k).Sat σ.1).card : ℝ) := by
    exact_mod_cast twoProverGame_card_accept_le φ σ
  linarith [card_sat_le φ h σ.1, hcount]

omit [DecidableEq Var] in
/-- **Håstad–Khot §2.2, the soundness of the basic protocol**: "if a fraction `c` of the clauses
can be satisfied simultaneously then the optimal strategy of `P₁` and `P₂` convinces `V` with
probability `(2 + c)/3`".

The argument is the standard one: fix a strategy `(a, b)`; call a clause `k` *good* if `P₁`'s
repaired answer `(φ.clause k).repair (b k)` agrees with `a` at all three of its variables.  On a
good clause the verifier always accepts (`twoProverGame_wins_iff`), on any other clause it accepts
at most `2` of the `3` equally likely positions (`card_filter_prod_fin3_le`), and the assignment `a`
satisfies every good clause (`Clause3.sat_of_forall_eq_repair`, since `repair` always returns a
clause-satisfying answer), so the good clauses are at most a `c`-fraction (`card_sat_le`).

The step "agrees with `a` on all three of its variables" is exactly where `Clause3.var_inj` is
needed: it is `Clause3.posOf_var` that turns the projection's single read at `posOf x` into a
constraint at every position.  Without it the statement is false — see the counterexample in the
`Clause3` docstring. -/
theorem twoProverGame_value_le (φ : CNF3 Var) [NeZero φ.numClauses] {c : ℝ}
    (h : ∀ τ : Var → Bool, φ.satFrac τ ≤ c) :
    (twoProverGame φ).value ≤ (2 + c) / 3 :=
  (twoProverGame φ).value_le_of_forall_strategy fun σ => twoProverGame_winProb_le φ h σ

end Game

/-! ## Theorem 2.1: composing §2.2 soundness with parallel repetition

Rao's theorem (`Games.ProjectionGame.parallel_repetition_large`) bounds
`(G.parallelRepeat n).value` by `(1 - ε/2) ^ ⌊ε n / 500000⌋` for a game of value `≤ 1 - ε`,
provided `n` is large enough (`largeEnoughForRao ε n`).  A bound `d ^ u` valid for every `u`
follows from two further facts:

* below the threshold, the repeated value is still at most the one-shot value
  (`Games.ProjectionGame.parallelRepeat_value_le_value_of_pos`), which is `1 - ε`;
  choosing `d ≥ (1 - ε) ^ (1 / n₀)` covers all `1 ≤ u ≤ n₀`;
* above it, `⌊ε u / 500000⌋ ≥ ε u / 10⁶` once `u ≥ 10⁶ / ε`, so `(1 - ε/2) ^ ⌊ε u / 500000⌋` is at
  most `((1 - ε/2) ^ (ε / 10⁶)) ^ u`.

`raoStart ε` is a threshold for which both hold. -/

/-- The threshold beyond which Rao's large-`n` theorem applies with gap `ε` and its floored
exponent `⌊ε n / 500000⌋` is at least `ε n / 10⁶`. -/
noncomputable def raoStart (ε : ℝ) : ℕ :=
  max (max ⌈(1000000 : ℝ) * ε⁻¹ ^ 2 * log2 ((1000000 : ℝ) * ε⁻¹ ^ 2)⌉₊
        ⌈(1000000 : ℝ) / ε⌉₊) 1

theorem one_le_raoStart (ε : ℝ) : 1 ≤ raoStart ε := le_max_right _ _

theorem raoStart_pos (ε : ℝ) : 0 < raoStart ε := one_le_raoStart ε

/-- Above `raoStart ε` the hypothesis of `parallel_repetition_large` holds. -/
theorem largeEnoughForRao_of_raoStart_le {ε : ℝ} {n : ℕ} (h : raoStart ε ≤ n) :
    largeEnoughForRao ε n := by
  refine le_trans (Nat.le_ceil _) ?_
  have : ⌈(1000000 : ℝ) * ε⁻¹ ^ 2 * log2 ((1000000 : ℝ) * ε⁻¹ ^ 2)⌉₊ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h
  exact_mod_cast this

/-- Above `raoStart ε` the floored Rao exponent is at least `ε n / 10⁶`. -/
theorem le_floor_raoExponent {ε : ℝ} {n : ℕ} (hε : 0 < ε) (h : raoStart ε ≤ n) :
    ε * (n : ℝ) / 1000000 ≤ (Nat.floor (ε * (n : ℝ) / 500000) : ℝ) := by
  have hceil : ⌈(1000000 : ℝ) / ε⌉₊ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  have hn : (1000000 : ℝ) / ε ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hmul : (1000000 : ℝ) ≤ ε * (n : ℝ) := by
    rw [div_le_iff₀ hε] at hn
    linarith
  have hfloor := Nat.sub_one_lt_floor (ε * (n : ℝ) / 500000)
  linarith

/-- The soundness gap `(1 − c)/3` of the basic two-prover protocol at satisfiability `c`: its value
is at most `1 − hkGap c = (2 + c)/3`. -/
noncomputable def hkGap (c : ℝ) : ℝ := (1 - c) / 3

theorem hkGap_pos {c : ℝ} (hc1 : c < 1) : 0 < hkGap c := by
  unfold hkGap; linarith

theorem hkGap_le_one {c : ℝ} (hc0 : 0 ≤ c) : hkGap c ≤ 1 := by
  unfold hkGap; linarith

theorem one_sub_hkGap_pos {c : ℝ} (hc0 : 0 ≤ c) : 0 < 1 - hkGap c := by
  unfold hkGap; linarith

theorem one_sub_hkGap_half_pos {c : ℝ} (hc0 : 0 ≤ c) : 0 < 1 - hkGap c / 2 := by
  unfold hkGap; linarith

/-- **The base `d_c` of Theorem 2.1.**  The first term handles the repetitions above `raoStart`,
the second the ones below it. -/
noncomputable def hkBase (c : ℝ) : ℝ :=
  max ((1 - hkGap c / 2) ^ (hkGap c / 1000000))
      ((1 - hkGap c) ^ ((raoStart (hkGap c) : ℝ))⁻¹)

theorem hkBase_nonneg {c : ℝ} (hc0 : 0 ≤ c) : 0 ≤ hkBase c :=
  le_trans (Real.rpow_nonneg (le_of_lt (one_sub_hkGap_half_pos hc0)) _) (le_max_left _ _)

theorem hkBase_lt_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : hkBase c < 1 := by
  have hg := hkGap_pos hc1
  refine max_lt ?_ ?_
  · exact Real.rpow_lt_one (le_of_lt (one_sub_hkGap_half_pos hc0)) (by linarith) (by linarith)
  · refine Real.rpow_lt_one (le_of_lt (one_sub_hkGap_pos hc0)) (by linarith) ?_
    have : (0 : ℝ) < (raoStart (hkGap c) : ℝ) := by
      exact_mod_cast raoStart_pos (hkGap c)
    positivity

theorem hkBase_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : hkBase c ≤ 1 :=
  le_of_lt (hkBase_lt_one hc0 hc1)

/-- Above the threshold: Rao's floored bound is at most `hkBase c ^ u`. -/
theorem rao_pow_le_hkBase_pow {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {u : ℕ}
    (hu : raoStart (hkGap c) ≤ u) :
    (1 - hkGap c / 2) ^ Nat.floor (hkGap c * (u : ℝ) / 500000) ≤ hkBase c ^ u := by
  have ha0 : 0 < 1 - hkGap c / 2 := one_sub_hkGap_half_pos hc0
  have ha1 : 1 - hkGap c / 2 ≤ 1 := by
    have := hkGap_pos hc1; linarith
  have hfl := le_floor_raoExponent (hkGap_pos hc1) hu
  calc (1 - hkGap c / 2) ^ Nat.floor (hkGap c * (u : ℝ) / 500000)
      = (1 - hkGap c / 2) ^ ((Nat.floor (hkGap c * (u : ℝ) / 500000) : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ (1 - hkGap c / 2) ^ (hkGap c / 1000000 * (u : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_ge ha0 ha1 ?_
        calc hkGap c / 1000000 * (u : ℝ) = hkGap c * (u : ℝ) / 1000000 := by ring
          _ ≤ _ := hfl
    _ = ((1 - hkGap c / 2) ^ (hkGap c / 1000000)) ^ ((u : ℕ) : ℝ) :=
        Real.rpow_mul (le_of_lt ha0) _ _
    _ = ((1 - hkGap c / 2) ^ (hkGap c / 1000000)) ^ u := Real.rpow_natCast _ _
    _ ≤ hkBase c ^ u :=
        pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt ha0) _) (le_max_left _ _) u

/-- Below the threshold: the one-shot value `1 - ε` is already at most `hkBase c ^ u`. -/
theorem one_sub_hkGap_le_hkBase_pow {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {u : ℕ}
    (hu : u ≤ raoStart (hkGap c)) :
    1 - hkGap c ≤ hkBase c ^ u := by
  have hn0 : (0 : ℝ) < (raoStart (hkGap c) : ℝ) := by
    exact_mod_cast raoStart_pos (hkGap c)
  have hv0 : 0 < 1 - hkGap c := one_sub_hkGap_pos hc0
  have hb0 : 0 ≤ (1 - hkGap c) ^ ((raoStart (hkGap c) : ℝ))⁻¹ :=
    Real.rpow_nonneg (le_of_lt hv0) _
  have hpow : ((1 - hkGap c) ^ ((raoStart (hkGap c) : ℝ))⁻¹) ^ (raoStart (hkGap c))
      = 1 - hkGap c := by
    rw [← Real.rpow_natCast (((1 - hkGap c) ^ ((raoStart (hkGap c) : ℝ))⁻¹)) (raoStart (hkGap c)),
      ← Real.rpow_mul (le_of_lt hv0), inv_mul_cancel₀ (ne_of_gt hn0), Real.rpow_one]
  calc 1 - hkGap c
      = ((1 - hkGap c) ^ ((raoStart (hkGap c) : ℝ))⁻¹) ^ (raoStart (hkGap c)) := hpow.symm
    _ ≤ hkBase c ^ (raoStart (hkGap c)) :=
        pow_le_pow_left₀ hb0 (le_max_right _ _) _
    _ ≤ hkBase c ^ u :=
        pow_le_pow_of_le_one (hkBase_nonneg hc0) (hkBase_le_one hc0 hc1) hu

/-- **Theorem 2.1 of Håstad–Khot.**  If only a fraction `c < 1` of the clauses of `φ` can be
simultaneously satisfied, no strategy of `P₁` and `P₂` makes the verifier of `2PP(u)` accept with
probability greater than `d_c ^ u`, where `0 ≤ d_c < 1` depends only on `c`.

The constant `d` is chosen before the formula, the variable type and the number of repetitions.

This composes `twoProverGame_value_le` above with the parallel repetition theorem
(`Games.ProjectionGame.parallel_repetition_large`, Rao's theorem).  Rao's bound only applies for
`u ≥ raoStart ε`; below that threshold the repeated value is bounded by the one-shot value
(`parallelRepeat_value_le_value_of_pos`), and `hkBase` is chosen large enough to absorb both
regimes. -/
theorem twoPP_value_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧
      ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
        (_ : NeZero φ.numClauses) (u : ℕ),
        (∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
          (twoPP φ u).value ≤ d ^ u := by
  refine ⟨hkBase c, hkBase_nonneg hc0, hkBase_lt_one hc0 hc1, ?_⟩
  intro Var hFin hDec φ hNZ u h
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [pow_zero]
    exact (twoPP φ 0).value_le_one
  have hval : (twoProverGame φ).value ≤ 1 - hkGap c := by
    have hv := twoProverGame_value_le φ h
    unfold hkGap
    linarith
  by_cases hbig : raoStart (hkGap c) ≤ u
  · exact le_trans
      (Games.ProjectionGame.parallel_repetition_large
        (G := twoProverGame φ) (ε := hkGap c) (n := u)
        (hkGap_pos hc1) (hkGap_le_one hc0) hval (largeEnoughForRao_of_raoStart_le hbig))
      (rao_pow_le_hkBase_pow hc0 hc1 hbig)
  · exact le_trans
      (le_trans (Games.ProjectionGame.parallelRepeat_value_le_value_of_pos
        (G := twoProverGame φ) u hu) hval)
      (one_sub_hkGap_le_hkBase_pow hc0 hc1 (Nat.le_of_lt (Nat.lt_of_not_le hbig)))

end Hardness.HastadKhot
