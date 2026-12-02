import PCP.SlidingScale.Conjectures
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Finite systems of linear inequalities and maximal satisfaction
-/

namespace PCP.SlidingScale

noncomputable section

/--
A finite system of `m` linear inequalities in `n` real variables:  inequality `i` reads
`rhs i ≤ ∑ j, coeff i j * x j`.

The inequalities are non-strict (closed half-spaces), the usual convention for
linear-programming feasibility (`Ax ≥ b`).
-/
structure LinearInequalitySystem (n m : ℕ) where
  /-- `coeff i j` is the coefficient of variable `j` in inequality `i`. -/
  coeff : Fin m → Fin n → ℝ
  /-- `rhs i` is the right-hand side of inequality `i`. -/
  rhs : Fin m → ℝ

namespace LinearInequalitySystem

variable {n m : ℕ} (I : LinearInequalitySystem n m)

/-- The assignment `x` satisfies inequality `i`. -/
def Satisfies (x : Fin n → ℝ) (i : Fin m) : Prop :=
  I.rhs i ≤ ∑ j, I.coeff i j * x j

/-- The satisfaction of each inequality by a fixed assignment is decidable (noncomputably,
via the classical decidability of `≤` on `ℝ`), so `satisfiedCount` below can be a
`Finset.filter`. -/
instance decidableSatisfies (x : Fin n → ℝ) : DecidablePred (I.Satisfies x) := fun _ =>
  inferInstanceAs (Decidable (_ ≤ _))

/-- The number of inequalities `x` satisfies. -/
def satisfiedCount (x : Fin n → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (I.Satisfies x)).card

/-- The satisfied count is at most `m`. -/
theorem satisfiedCount_le (x : Fin n → ℝ) : I.satisfiedCount x ≤ m := by
  unfold satisfiedCount
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp

/-- The fraction of inequalities `x` satisfies.  For `m = 0` it is `0 / 0 = 0`; the theorems
that need a meaningful fraction assume `0 < m`. -/
def satFrac (x : Fin n → ℝ) : ℝ := (I.satisfiedCount x : ℝ) / (m : ℝ)

/-- The satisfied fraction is nonnegative. -/
theorem satFrac_nonneg (x : Fin n → ℝ) : 0 ≤ I.satFrac x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The satisfied fraction is at most one. -/
theorem satFrac_le_one (x : Fin n → ℝ) : I.satFrac x ≤ 1 := by
  unfold satFrac
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · simp [hm0]
  · rw [div_le_one (by exact_mod_cast hm0)]
    exact_mod_cast I.satisfiedCount_le x

/-- Every satisfied fraction lies in the finite set `{0/m, 1/m, …, m/m}`: `satFrac` is an
integer count divided by the fixed denominator `m`, so its range is finite even though the
domain `Fin n → ℝ` is not.  This is what makes the supremum `optValue` attained. -/
theorem finite_range_satFrac : (Set.range I.satFrac).Finite := by
  refine Set.Finite.subset (Set.finite_range fun k : Fin (m + 1) => (k.val : ℝ) / (m : ℝ)) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨I.satisfiedCount x, Nat.lt_succ_of_le (I.satisfiedCount_le x)⟩, rfl⟩

/-- The range of `satFrac` is bounded above by `1`. -/
theorem bddAbove_range_satFrac : BddAbove (Set.range I.satFrac) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact I.satFrac_le_one x⟩

/-- The optimum value of the system: the supremum of the satisfied fraction over all
assignments `x : Fin n → ℝ`. -/
def optValue : ℝ := sSup (Set.range I.satFrac)

/-- Every assignment's satisfied fraction is at most the optimum. -/
theorem satFrac_le_optValue (x : Fin n → ℝ) : I.satFrac x ≤ I.optValue :=
  le_csSup I.bddAbove_range_satFrac (Set.mem_range_self x)

/-- The optimum value is at most one. -/
theorem optValue_le_one : I.optValue ≤ 1 :=
  csSup_le (Set.range_nonempty I.satFrac) (by rintro _ ⟨x, rfl⟩; exact I.satFrac_le_one x)

/-- The optimum value is nonnegative. -/
theorem optValue_nonneg : 0 ≤ I.optValue :=
  (I.satFrac_nonneg fun _ => 0).trans (I.satFrac_le_optValue _)

/-- **The optimum is attained**: since `satFrac`'s range is finite (`finite_range_satFrac`),
its supremum is one of its values, not merely a limit of them. -/
theorem exists_satFrac_eq_optValue : ∃ x : Fin n → ℝ, I.satFrac x = I.optValue :=
  (Set.range_nonempty I.satFrac).csSup_mem I.finite_range_satFrac

/-- An assignment satisfying every inequality has satisfied fraction exactly one. -/
theorem satFrac_eq_one_of_forall (hm : 0 < m) {x : Fin n → ℝ}
    (hx : ∀ i, I.Satisfies x i) : I.satFrac x = 1 := by
  have hcount : I.satisfiedCount x = m := by
    unfold satisfiedCount
    rw [Finset.filter_true_of_mem fun i _ => hx i]
    simp
  unfold satFrac
  rw [hcount, div_self (by exact_mod_cast hm.ne')]

/-- A satisfied fraction of exactly one forces every inequality to be satisfied
(`m > 0` is needed: with `m = 0` the fraction is `0`, not `1`, regardless of feasibility). -/
theorem forall_satisfies_of_satFrac_eq_one (hm : 0 < m) {x : Fin n → ℝ}
    (hx : I.satFrac x = 1) : ∀ i, I.Satisfies x i := by
  have hcount : I.satisfiedCount x = m := by
    unfold satFrac at hx
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have := (div_eq_one_iff_eq hm').mp hx
    exact_mod_cast this
  have hsub : (Finset.univ : Finset (Fin m)).filter (I.Satisfies x)
      ⊆ (Finset.univ : Finset (Fin m)) := Finset.filter_subset _ _
  have heq : (Finset.univ : Finset (Fin m)).filter (I.Satisfies x)
      = (Finset.univ : Finset (Fin m)) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    unfold satisfiedCount at hcount
    simp [hcount]
  intro i
  have hmem : i ∈ (Finset.univ : Finset (Fin m)).filter (I.Satisfies x) := by
    rw [heq]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hmem).2

/-- **`optValue = 1` iff the system is exactly feasible** (for `0 < m`).

For a supremum over an infinite domain the forward direction could fail (the value `1` might
only be approached).  Here the optimum is attained (`exists_satFrac_eq_optValue`), and
`forall_satisfies_of_satFrac_eq_one` turns an assignment of value `1` into a feasible one. -/
theorem optValue_eq_one_iff_feasible (hm : 0 < m) :
    I.optValue = 1 ↔ ∃ x : Fin n → ℝ, ∀ i, I.Satisfies x i := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := I.exists_satFrac_eq_optValue
    rw [h] at hx
    exact ⟨x, I.forall_satisfies_of_satFrac_eq_one hm hx⟩
  · rintro ⟨x, hx⟩
    exact le_antisymm I.optValue_le_one
      ((I.satFrac_eq_one_of_forall hm hx) ▸ I.satFrac_le_optValue x)

/-- A row with a nonzero coefficient is satisfiable: scale the assignment along that row far
enough. -/
theorem exists_satisfies_of_row_ne_zero {i : Fin m} {j₀ : Fin n} (hj₀ : I.coeff i j₀ ≠ 0) :
    ∃ x : Fin n → ℝ, I.Satisfies x i := by
  set S : ℝ := ∑ j, (I.coeff i j) ^ 2 with hS
  have hSpos : 0 < S := by
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ _, ?_⟩
    exact sq_pos_of_ne_zero hj₀
  set t : ℝ := (max (I.rhs i) 0 + 1) / S with ht
  refine ⟨fun j => t * I.coeff i j, ?_⟩
  have hsum : ∑ j, I.coeff i j * (t * I.coeff i j) = t * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  show I.rhs i ≤ ∑ j, I.coeff i j * (t * I.coeff i j)
  rw [hsum, ht, div_mul_cancel₀ _ hSpos.ne']
  exact (le_max_left (I.rhs i) 0).trans (by linarith)

/-- A row with a right-hand side that is already nonpositive is satisfiable by the zero
assignment, regardless of its coefficients (in particular this covers the all-zero-row
case). -/
theorem exists_satisfies_of_rhs_nonpos {i : Fin m} (hrhs : I.rhs i ≤ 0) :
    ∃ x : Fin n → ℝ, I.Satisfies x i := by
  refine ⟨fun _ => 0, ?_⟩
  show I.rhs i ≤ ∑ j, I.coeff i j * 0
  simpa using hrhs

/-- Every inequality is satisfiable by *some* assignment, unless it has an all-zero row of
coefficients and a strictly positive right-hand side (an inequality that is never
true). -/
theorem exists_satisfies_single (i : Fin m)
    (h : (∃ j, I.coeff i j ≠ 0) ∨ I.rhs i ≤ 0) : ∃ x : Fin n → ℝ, I.Satisfies x i := by
  rcases h with ⟨j₀, hj₀⟩ | hrhs
  · exact I.exists_satisfies_of_row_ne_zero hj₀
  · exact I.exists_satisfies_of_rhs_nonpos hrhs

/-- **Trivial lower bound.** If inequality `i` has a nonzero coefficient or a nonpositive
right-hand side, it is satisfiable by itself, and so the optimum is at least `1/m`. -/
theorem optValue_ge_of_exists_satisfiable (hm : 0 < m) {i : Fin m}
    (h : (∃ j, I.coeff i j ≠ 0) ∨ I.rhs i ≤ 0) : 1 / (m : ℝ) ≤ I.optValue := by
  obtain ⟨x, hx⟩ := I.exists_satisfies_single i h
  have hcount : 1 ≤ I.satisfiedCount x := by
    unfold satisfiedCount
    have : i ∈ (Finset.univ : Finset (Fin m)).filter (I.Satisfies x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
    exact Finset.card_pos.mpr ⟨i, this⟩
  have : 1 / (m : ℝ) ≤ I.satFrac x := by
    unfold satFrac
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by exact_mod_cast hm.le)
  exact this.trans (I.satFrac_le_optValue x)

end LinearInequalitySystem

/--
A finite Learning-Halfspace instance with rational coefficients and right-hand sides, the
target type of `HalfspaceHardUpToPolyFactors`.

The data are rational because an instance of an algorithmic problem must be finitely
describable: `Fin m → Fin n → ℚ` is a countable type of instances, while real coefficients are
not.  `toSystem` casts the data to `ℝ`, and the value theory of `LinearInequalitySystem`
applies unchanged.
-/
structure BundledHalfspaceSystem where
  /-- number of variables -/
  n : ℕ
  /-- number of inequalities -/
  m : ℕ
  /-- coefficients, as rationals -/
  coeff : Fin m → Fin n → ℚ
  /-- right-hand sides, as rationals -/
  rhs : Fin m → ℚ

namespace BundledHalfspaceSystem

variable (B : BundledHalfspaceSystem)

/-- The underlying real-coefficient `LinearInequalitySystem`, casting the rational data. -/
def toSystem : LinearInequalitySystem B.n B.m where
  coeff := fun i j => (B.coeff i j : ℝ)
  rhs := fun i => (B.rhs i : ℝ)

/-- The instance size: variables plus inequalities, in the idiom of
`BundledProjectionGame.size` / `BundledCSP.size`. -/
def size : ℕ := B.n + B.m

/-- The optimum value of the underlying system. -/
def optValue : ℝ := B.toSystem.optValue

/-- The YES side of a gap: some assignment achieves satisfied fraction at least `t`. -/
def Yes (t : ℝ) : Prop := ∃ x : Fin B.n → ℝ, t ≤ B.toSystem.satFrac x

/-- The NO side of a gap: no assignment achieves satisfied fraction more than `t`. -/
def No (t : ℝ) : Prop := ∀ x : Fin B.n → ℝ, B.toSystem.satFrac x ≤ t

/-- `Yes t` is equivalent to the optimum being at least `t`. -/
theorem yes_iff_optValue_le (t : ℝ) : B.Yes t ↔ t ≤ B.optValue := by
  unfold Yes optValue LinearInequalitySystem.optValue
  constructor
  · rintro ⟨x, hx⟩
    exact hx.trans (le_csSup B.toSystem.bddAbove_range_satFrac (Set.mem_range_self x))
  · intro h
    obtain ⟨x, hx⟩ := B.toSystem.exists_satFrac_eq_optValue
    exact ⟨x, h.trans_eq hx.symm⟩

/-- `No t` is equivalent to the optimum being at most `t`. -/
theorem no_iff_optValue_le (t : ℝ) : B.No t ↔ B.optValue ≤ t := by
  unfold No optValue LinearInequalitySystem.optValue
  constructor
  · intro h
    exact csSup_le (Set.range_nonempty B.toSystem.satFrac) (by rintro _ ⟨x, rfl⟩; exact h x)
  · intro h x
    exact (B.toSystem.satFrac_le_optValue x).trans h

end BundledHalfspaceSystem

/--
**Hardness of Learning Halfspaces up to polynomial factors** (the conclusion of §5, item 8),
for the maximisation problem: there is a constant `c > 0`, a floor `eps0` with an
inverse-polynomial lower bound and a polynomial size bound such that, for every error
function `eps` with `eps0 ≤ eps < 1`, a `SizedGapReduction` from the source promise problem
`P` (bundled over all input sizes as `Σ n, P.Inst n`) maps YES instances to systems with an
assignment of satisfied fraction `1` and NO instances to systems of optimum at most
`1 / N ^ c`, where `N` is the produced instance's size.

The completeness threshold is `1` because the YES side of `ProjectionGamesConjecture` is
`BundledProjectionGame.Perfect` (Label-Cover value exactly `1`); by
`LinearInequalitySystem.optValue_eq_one_iff_feasible` it means an exactly feasible system.
The NO side `1 / N ^ c` is the "up to polynomial factors" weakening of the Label-Cover
soundness error.

As written the definition is satisfied trivially: `eps0` has only a lower bound
(`PolyLowerBoundInN`) and the target promises do not depend on `eps`, so `eps0 = fun _ => 2`
makes the `∀ eps` clause vacuous.  A faithful statement needs `∀ n, eps0 n < 1` (or
`InversePolyInN eps0`), as in `ProjectionGamesConjecture`.
-/
def HalfspaceHardUpToPolyFactors (P : SizedPromiseProblem) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ eps0 : ℕ → ℝ, PolyLowerBoundInN eps0 ∧
      ∃ bound : ℕ → ℕ, PolyInN (fun n => (bound n : ℝ)) ∧
        ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
          Nonempty (SizedGapReduction
            (fun s : Σ n : ℕ, P.Inst n => s.1) BundledHalfspaceSystem.size
            (fun s => P.Yes s.2) (fun s => P.No s.2)
            (fun B => B.Yes 1)
            (fun B => B.No (1 / (B.size : ℝ) ^ c))
            bound)

end

end PCP.SlidingScale
