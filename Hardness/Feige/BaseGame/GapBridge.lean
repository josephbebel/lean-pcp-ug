import Hardness.Feige.Regularization.Regular
import Hardness.Feige.Regularization.Soundness
import Hardness.Feige.BaseGame.Shape

/-!
# From the per-assignment gap to Feige's `ε`, and on to the base game

`Hardness.Feige.Basic` measures the gap per assignment (`unsatFracAt φ τ`), because that is the
form the charging argument of `Hardness.Feige.Regularization.Soundness` produces.
`Hardness.Feige.BaseGame.TwoProver` measures it intrinsically
(`unsatFrac φ = 1 - maxSatFrac φ`), because that is Feige's `ε` in §2.2 of *A threshold of ln n
for approximating set cover*, and the form `Hardness.Feige.BaseGame.Shape` feeds to the two-prover
game.  `le_unsatFrac_iff` is the dictionary between them.

The rest of the file applies that dictionary to `Hardness.Feige.reduce` and passes the result to
`Hardness.Feige.feigeBundled`, the `(3,5,7,2)`-biregular projection label cover of §2.2: for a
bounded-occurrence source formula with a `δ` gap, `baseGameOf` is a `UniqueGames.DKKMS.BundledGame`
of the base shape `FourToOne.TheoremA2Slice.IsBaseGameShape` (the base game of Theorem A.2 of
*On the Hardness of 4-to-1 Games with Perfect Completeness*, TR26-179) with value `1` on
satisfiable inputs and at most `1 - δ/(210 B)` on gapped ones.  The `/3` is Proposition 2.2.1:
the verifier's consistency check catches an unsatisfied clause only at one of its three
variables.
-/

noncomputable section

namespace Hardness.Feige

open HastadKhot

variable {Var : Type*} [Fintype Var] [DecidableEq Var]

/-- **The two gap measurements agree.**  A lower bound on the unsatisfied fraction of *every*
assignment is the same thing as a lower bound on Feige's `ε`, the unsatisfied fraction of a best
assignment. -/
theorem le_unsatFrac_iff (φ : CNF3 Var) (hne : φ.numClauses ≠ 0) {ε : ℝ} :
    ε ≤ unsatFrac φ ↔ ∀ τ, ε ≤ unsatFracAt φ τ := by
  simp only [unsatFrac, maxSatFrac, unsatFracAt_eq_one_sub_satFrac φ _ hne]
  rw [le_sub_comm, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies, le_sub_comm]

/-- **Property (4) in Feige's `ε` form.**  If no assignment of `ψ` satisfies more than a
`(1 - δ)`-fraction of its clauses, then no assignment of `reduce ψ` satisfies more than a
`(1 - δ/(70B))`-fraction of its clauses. -/
theorem le_unsatFrac_reduce (ψ : CNFB) {B : ℕ} (hB : ψ.BoundedOcc B) (hB1 : 1 ≤ B) {δ : ℝ}
    (hne : ψ.numClauses ≠ 0) (hδ : ∀ τ, δ ≤ ψ.unsatFrac τ) :
    δ / (70 * B) ≤ unsatFrac (reduce ψ) := by
  have hne' : (reduce ψ).numClauses ≠ 0 := by
    rw [numClauses_reduce]
    omega
  exact (le_unsatFrac_iff (reduce ψ) hne').mpr fun σ => unsatFracAt_reduce_ge ψ hB hB1 hδ σ

/-! ## `Is3CNF5` is `IsThreeCNF5`

`Hardness.Feige.BaseGame.TwoProver` counts the *clauses* containing a variable;
`Hardness.Feige.Basic` counts the (clause, position) *slots*.  They agree, because
`Clause3.var_inj` forbids a variable from occupying two positions of one clause — the same fact that
makes `Is3CNF5` Feige's shape at all. -/

theorem occCount_eq_card_occurrences (φ : CNF3 Var) (x : Var) :
    occCount φ x = (occurrences φ x).card := by
  classical
  refine Finset.card_nbij Prod.fst ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, occ, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, occurrences, Finset.mem_univ, true_and]
    exact ⟨p.2, hp⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, occ, Finset.mem_univ,
      true_and] at hp hq
    have h2 : p.2 = q.2 := (φ.clause p.1).var_inj (by rw [hp, ← hq, hpq])
    exact Prod.ext hpq h2
  · intro k hk
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, occurrences, Finset.mem_univ,
      true_and] at hk
    obtain ⟨i, hi⟩ := hk
    exact ⟨(k, i), by simp [occ, hi], rfl⟩

/-- **The two 3CNF-5 predicates agree.**  `Hardness.Feige.Is3CNF5` (5-regularity alone)
implies `Hardness.Feige.IsThreeCNF5` (5-regularity together with the `5n/3` clause count), because
the clause count is a *consequence* of 5-regularity — `numClauses_of_is3CNF5`. -/
theorem isThreeCNF5_of_is3CNF5 {φ : CNF3 Var} (h : Is3CNF5 φ) : IsThreeCNF5 φ :=
  ⟨numClauses_of_is3CNF5 h, fun x => (occCount_eq_card_occurrences φ x).symm.trans (h x)⟩

/-! ## The base game of a reduced formula -/

instance instNeZeroNumClausesReduce (ψ : CNFB) [NeZero ψ.numClauses] :
    NeZero (reduce ψ).numClauses := by
  refine ⟨?_⟩
  rw [numClauses_reduce]
  have := NeZero.ne ψ.numClauses
  omega

/-- **Feige's base game of the reduced formula**, total in `ψ`.  When `ψ` has no clauses it is
`UniqueGames.DKKMS.trivialGame`; the theorems below assume `NeZero ψ.numClauses`.  Defining it for
every `ψ`, with no instance argument, lets the game appear in a statement that quantifies over bit
strings. -/
def baseGameOf (ψ : CNFB) : UniqueGames.DKKMS.BundledGame :=
  if h : ψ.numClauses = 0 then UniqueGames.DKKMS.trivialGame
  else
    letI : NeZero ψ.numClauses := ⟨h⟩
    feigeBundled (reduce ψ) (var5Numbering ψ)

theorem baseGameOf_eq (ψ : CNFB) [NeZero ψ.numClauses] :
    baseGameOf ψ = feigeBundled (reduce ψ) (var5Numbering ψ) := by
  rw [baseGameOf, dite_eq_right_of_eq_false (by simpa using NeZero.ne ψ.numClauses)]

/-- **The shape**: `(3,5)`-biregular, alphabets `7` and `2`, projection constraints — Theorem A.2's
base profile. -/
theorem isBaseGameShape_baseGameOf (ψ : CNFB) [NeZero ψ.numClauses] :
    FourToOne.TheoremA2Slice.IsBaseGameShape (baseGameOf ψ) := by
  rw [baseGameOf_eq]
  exact feigeBundled_isBaseGameShape (reduce ψ) (var5Numbering ψ) (isThreeCNF5_of_is3CNF5 (is3CNF5_reduce ψ))

/-- **The YES side**: a satisfiable source formula gives a game of value `1`. -/
theorem yes_baseGameOf (ψ : CNFB) [NeZero ψ.numClauses] (h : ψ.Satisfiable) :
    UniqueGames.DKKMS.BundledGame.Yes (baseGameOf ψ) 1 := by
  obtain ⟨σ, hσ⟩ := satisfiable_reduce h
  rw [baseGameOf_eq]
  exact feigeBundled_yes (reduce ψ) (var5Numbering ψ) hσ

/-- **The NO side**: a `δ` gap in the source formula becomes a `δ/(210 B)` gap in the game.  The
factor `70 B` is the reduction (property (4)) and the factor `3` is Proposition 2.2.1. -/
theorem no_baseGameOf (ψ : CNFB) [NeZero ψ.numClauses] {B : ℕ} (hB : ψ.BoundedOcc B)
    (hB1 : 1 ≤ B) {δ : ℝ} (hδ : ∀ τ, δ ≤ ψ.unsatFrac τ) :
    UniqueGames.DKKMS.BundledGame.No (baseGameOf ψ) (1 - δ / (210 * B)) := by
  have hgap := le_unsatFrac_reduce ψ hB hB1 (NeZero.ne ψ.numClauses) hδ
  have hBpos : (0 : ℝ) < 70 * B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    linarith
  have harith : δ / (210 * B) ≤ δ / (70 * B) / 3 := by
    rw [div_div]
    have : (70 : ℝ) * B * 3 = 210 * B := by ring
    rw [this]
  rw [baseGameOf_eq]
  intro c
  refine le_trans (feigeBundled_no (reduce ψ) (var5Numbering ψ) c) ?_
  have : δ / (70 * B) / 3 ≤ unsatFrac (reduce ψ) / 3 := by linarith
  linarith

end Hardness.Feige
