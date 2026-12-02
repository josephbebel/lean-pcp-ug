import PCP.Max3Lin.Bit
import Codes.Hadamard.Basic
import Boolean.FKN.CubeFourier
import UniqueGames.DKKMS.Statements
import PCP.SlidingScale.Conjectures

/-!
# §5, item 2: 3Lin near the random-assignment threshold

This module formalizes the second implication listed in §5 of Moshkovitz,
*Sliding Scale Conjectures in PCP* (2019):

> **2. 3Lin**: The input consists of `m` linear equations over `n` Boolean variables, where
> each equation depends on three variables.  The task is to assign the variables so as many
> equations as possible are satisfied.  A random assignment satisfies half of the equations
> in expectation.  The linear Projection Games Conjecture implies hardness of satisfying
> `1/2 + 1/poly n` fraction of the equations [31].

## What is proved

* **The random-assignment baseline.**  For a weighted MAX-3LIN instance whose every equation
  depends on three *distinct* variables, the expectation of `PCP.WeightedMax3Lin.bitSatProb`
  over a uniformly random `τ : Var → Bool` is exactly `1/2`
  (`avgBitSatProb_eq_half`), and therefore `1/2 ≤ I.bitValue` (`half_le_bitValue`).  The
  unweighted gap carrier below allows the source-paper convention of a nonempty support of at
  most three variables; its baseline is also proved by flipping any supported coordinate
  (`Max3Lin.avgSatFrac_eq_half`, `Max3Lin.exists_half_le_satFrac`).
  The crux in both cases is the fixed-point-free involution: flipping one variable in the
  support flips the equation's truth value, so the satisfying and falsifying assignments are in
  bijection.  The involution step itself is isolated as `two_mul_card_filter_of_flipping`.

  This is *why* the interesting threshold for 3Lin is `1/2 + something`: a NO promise of the
  form "no assignment satisfies more than `s`" is unsatisfiable for `s < 1/2`
  (`nonneg_of_gap3LinNearHalfNo`).  Compare the same remark at
  `UniqueGames.DKKMS.MainResultStatement`.

## The implication

* **The implication itself** (`gap3Lin_nearHalf_hardness_of_linearProjectionGames`) is proved
  below, with the gap predicate required for all sufficiently large input sizes.  The proof
  composes a linear projection game over `F₂` with the Hadamard code: each edge `e`, left query
  `α` and right query `β` give one equation in the Hadamard tables (`hadamardTestInstance`).
  The honest encoding of a labeling satisfies at least the fraction of equations that the
  labeling satisfies of edges (`hadamardTest_satFrac_ge_source_satFrac`), and a Fourier
  computation bounds the value of any table assignment by the value of a randomized labeling
  decoded from the squared Fourier coefficients.

## Why *linear* projection games are needed (§2)

Conjecture 2.4 is the only conjecture in the column with completeness error, and the column
explains why:

> Since there is an efficient algorithm that solves a fully satisfiable system of linear
> equations, in this case there must be completeness error too.

Polynomial time is not expressible in this component (there is no computational model; see
`PCP.SlidingScale.Basic`), so what is recorded here is the mathematical content the
efficient algorithm rests on: a 3Lin instance over `F₂` *is* an affine system
`A x = b` for an explicit `F₂`-linear map `A` (`threeLinSystem`), a fully satisfying
assignment exists exactly when `b` lies in the range of `A`
(`exists_satisfying_iff_rhs_mem_range`), and an instance of value `1` therefore hands one a
solution of a linear system (`exists_satisfying_of_satFrac_eq_one`).  Gaussian elimination —
the "efficient algorithm" — decides range membership and produces the solution; only its
*running time* is not expressed here.  The same fact is what forces the YES side of
`PCP.SlidingScale.LinearProjectionGamesConjecture` to be `1 - δ` rather than `1`.

§7 of the column asks for this section's 3Lin result to be generalized to other problems;
nothing here is specific to arity `3` except the finite support bound and the nonempty-support
involution used for the random-assignment baseline.
-/

namespace PCP.SlidingScale
open Boolean

noncomputable section


open Filter
open scoped BigOperators

/-! ## A fixed-point-free sign-flipping involution halves an event

This is the combinatorial crux of "a random assignment satisfies half of the equations":
an involution that flips the truth value of the event pairs up the satisfying and the
falsifying points.
-/

/-- **Halving by a truth-flipping involution.**  If `f` is an involution of a finite type that
flips the truth value of `P`, then exactly half the points satisfy `P`. -/
theorem two_mul_card_filter_of_flipping {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (f : α → α) (hf : Function.Involutive f) (hP : ∀ a, P (f a) ↔ ¬ P a) :
    2 * (Finset.univ.filter P).card = Fintype.card α := by
  classical
  have hcard : (Finset.univ.filter P).card
      = (Finset.univ.filter fun a => ¬ P a).card := by
    refine Finset.card_nbij' f f ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact fun h => ((hP a).1 h) ha
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (hP a).2 ha
    · intro a _
      exact hf a
    · intro a _
      exact hf a
  have hsum : (Finset.univ.filter P).card + (Finset.univ.filter fun a => ¬ P a).card
      = Fintype.card α := Finset.card_filter_add_card_filter_not _
  omega

/-! ## Flipping one Boolean coordinate -/

/-- Flip the value of a Boolean assignment at one variable. -/
def flipCoord {Var : Type*} [DecidableEq Var] (i : Var) (τ : Var → Bool) : Var → Bool :=
  Function.update τ i (!(τ i))

/-- At the flipped variable, `flipCoord` negates. -/
@[simp] theorem flipCoord_apply_self {Var : Type*} [DecidableEq Var] (i : Var)
    (τ : Var → Bool) : flipCoord i τ i = !(τ i) := by
  simp [flipCoord]

/-- Away from the flipped variable, `flipCoord` changes nothing. -/
theorem flipCoord_apply_of_ne {Var : Type*} [DecidableEq Var] {i j : Var} (h : j ≠ i)
    (τ : Var → Bool) : flipCoord i τ j = τ j := by
  simp [flipCoord, Function.update_of_ne h]

/-- Flipping the same variable twice is the identity: `flipCoord i` is an involution. -/
theorem flipCoord_involutive {Var : Type*} [DecidableEq Var] (i : Var) :
    Function.Involutive (flipCoord (Var := Var) i) := by
  intro τ
  funext j
  by_cases h : j = i
  · subst h
    simp [flipCoord]
  · simp [flipCoord_apply_of_ne h]

/-- Negating one of the three inputs of an `XOR` of three bits flips the equation's truth
value.  This is the whole content of "a random assignment satisfies half the equations". -/
theorem xor3_not_iff (a b c r : Bool) :
    (Bool.xor (Bool.xor (!a) b) c = r) ↔ ¬ (Bool.xor (Bool.xor a b) c = r) := by
  revert a b c r
  decide

/-! ## The random-assignment baseline for weighted MAX-3LIN

`PCP.WeightedMax3Lin` is the library's weighted MAX-3LIN carrier and
`PCP.WeightedMax3Lin.bitSatProb` its `F₂`/XOR satisfaction probability
(module `PCP.Max3Lin.Bit`).  Nothing in that structure forces the three literals of a
constraint to read distinct variables (unlike `UniqueGames.DKKMS.ThreeLin`, whose `vars` field
is a `Finset` of cardinality `3`), so distinctness is hypothesised, as `HasDistinctVars`,
rather than derived.

A remark on how much that hypothesis buys: for arity **three** it is not strictly necessary.
Three is odd, so some variable always occurs an odd number of times among the three literals,
and flipping *that* variable is already a truth-flipping involution; e.g. `x ⊕ x ⊕ x = b` and
`x ⊕ y ⊕ y = b` both hold for exactly half the assignments.  Proving the baseline in that
generality means splitting into the four coincidence patterns and choosing the flipped
variable accordingly; the hypothesis is kept because it is what §5, item 2 states ("each
equation depends on three variables") and because it makes the involution immediate.
-/

section Weighted

open PCP

variable {Var : Type*} [Fintype Var] [DecidableEq Var]

/-- Acceptance of a `3`-LIN constraint is decidable: it is an equation between two `Bool`s.
`bitSatProb` uses `Classical.dec` instead, so the two instances have to be
reconciled explicitly wherever both occur; `bitSatProb_eq_sum` does that once. -/
instance decidableBitAccepts (I : WeightedMax3Lin Var) (τ : Var → Bool) (c : I.Constraint) :
    Decidable (I.bitAccepts τ c) := by
  unfold WeightedMax3Lin.bitAccepts
  infer_instance

/-- **Each equation depends on three distinct variables.**  This is built into
`UniqueGames.DKKMS.ThreeLin` (whose `vars` field is a `Finset` of cardinality `3`) but not into
`PCP.WeightedMax3Lin`, so it must be assumed. -/
def HasDistinctVars (I : WeightedMax3Lin Var) : Prop :=
  ∀ c : I.Constraint,
    (I.lit₂ c).var ≠ (I.lit₁ c).var ∧ (I.lit₃ c).var ≠ (I.lit₁ c).var ∧
      (I.lit₃ c).var ≠ (I.lit₂ c).var

omit [Fintype Var] in
/-- Flipping the variable a literal reads negates the literal's Boolean value. -/
theorem bitEval_flipCoord_self (i : Var) (τ : Var → Bool) (l : PCP.Literal Var) (hl : l.var = i) :
    Literal.bitEval (flipCoord i τ) l = !(Literal.bitEval τ l) := by
  subst hl
  cases hτ : τ l.var <;> cases hn : l.neg <;>
    simp [Literal.bitEval, flipCoord, hτ, hn]

omit [Fintype Var] in
/-- Flipping a variable a literal does not read leaves the literal's value alone. -/
theorem bitEval_flipCoord_of_ne (i : Var) (τ : Var → Bool) (l : PCP.Literal Var)
    (hl : l.var ≠ i) : Literal.bitEval (flipCoord i τ) l = Literal.bitEval τ l := by
  simp [Literal.bitEval, flipCoord_apply_of_ne hl]

/-- **The involution.**  Flipping the first variable of a constraint whose three variables are
distinct flips the constraint's truth value. -/
theorem bitAccepts_flipCoord_iff (I : WeightedMax3Lin Var) (c : I.Constraint)
    (h2 : (I.lit₂ c).var ≠ (I.lit₁ c).var) (h3 : (I.lit₃ c).var ≠ (I.lit₁ c).var)
    (τ : Var → Bool) :
    I.bitAccepts (flipCoord (I.lit₁ c).var τ) c ↔ ¬ I.bitAccepts τ c := by
  unfold WeightedMax3Lin.bitAccepts
  rw [bitEval_flipCoord_self _ _ _ rfl, bitEval_flipCoord_of_ne _ _ _ h2,
    bitEval_flipCoord_of_ne _ _ _ h3]
  exact xor3_not_iff _ _ _ _

/-- **`Pr_τ[x_i ⊕ x_j ⊕ x_k = b] = 1/2` for distinct `i, j, k`**, in counting form: exactly
half the Boolean assignments satisfy a given equation. -/
theorem two_mul_card_bitAccepts (I : WeightedMax3Lin Var) (c : I.Constraint)
    (h2 : (I.lit₂ c).var ≠ (I.lit₁ c).var) (h3 : (I.lit₃ c).var ≠ (I.lit₁ c).var) :
    2 * (Finset.univ.filter fun τ : Var → Bool => I.bitAccepts τ c).card
      = Fintype.card (Var → Bool) :=
  two_mul_card_filter_of_flipping _ (flipCoord (I.lit₁ c).var)
    (flipCoord_involutive _) (bitAccepts_flipCoord_iff I c h2 h3)

/-- `two_mul_card_bitAccepts` over the reals. -/
theorem card_bitAccepts_eq_half (I : WeightedMax3Lin Var) (c : I.Constraint)
    (h2 : (I.lit₂ c).var ≠ (I.lit₁ c).var) (h3 : (I.lit₃ c).var ≠ (I.lit₁ c).var) :
    ((Finset.univ.filter fun τ : Var → Bool => I.bitAccepts τ c).card : ℝ)
      = (Fintype.card (Var → Bool) : ℝ) / 2 := by
  have h := two_mul_card_bitAccepts I c h2 h3
  have : (2 : ℝ) * ((Finset.univ.filter fun τ : Var → Bool => I.bitAccepts τ c).card : ℝ)
      = (Fintype.card (Var → Bool) : ℝ) := by exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) h
  linarith

omit [DecidableEq Var] in
/-- The satisfaction probability written out as a weighted sum of indicators. -/
theorem bitSatProb_eq_sum (I : WeightedMax3Lin Var) (τ : Var → Bool) :
    I.bitSatProb τ
      = ∑ c : I.Constraint, if I.bitAccepts τ c then ((I.weight.p c : ℝ)) else 0 := by
  classical
  unfold WeightedMax3Lin.bitSatProb Probability.FDist.prob
    Probability.FDist.probNNReal
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : I.bitAccepts τ c <;> simp [h]

omit [DecidableEq Var] in
/-- The total weight of a weighted MAX-3LIN instance is `1`, over the reals. -/
theorem sum_weight_eq_one (I : WeightedMax3Lin Var) :
    ∑ c : I.Constraint, ((I.weight.p c : ℝ)) = 1 := by
  have h := I.weight.mass_one
  exact_mod_cast congrArg (fun x : NNReal => (x : ℝ)) h

/-- **The expectation of `bitSatProb` over a uniformly random assignment.** -/
def avgBitSatProb (I : WeightedMax3Lin Var) : ℝ :=
  (∑ τ : Var → Bool, I.bitSatProb τ) / (Fintype.card (Var → Bool) : ℝ)

/-- Summing the indicator of an equation over all assignments gives its weight times the
number of satisfying assignments. -/
theorem sum_indicator_bitAccepts (I : WeightedMax3Lin Var) (c : I.Constraint) :
    (∑ τ : Var → Bool, if I.bitAccepts τ c then ((I.weight.p c : ℝ)) else 0)
      = ((I.weight.p c : ℝ))
        * ((Finset.univ.filter fun τ : Var → Bool => I.bitAccepts τ c).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **A random assignment satisfies half of the equations in expectation** (§5, item 2), in
its unnormalized form. -/
theorem sum_bitSatProb_eq (I : WeightedMax3Lin Var) (h : HasDistinctVars I) :
    (∑ τ : Var → Bool, I.bitSatProb τ) = (Fintype.card (Var → Bool) : ℝ) / 2 := by
  calc (∑ τ : Var → Bool, I.bitSatProb τ)
      = ∑ τ : Var → Bool, ∑ c : I.Constraint,
          if I.bitAccepts τ c then ((I.weight.p c : ℝ)) else 0 := by
        exact Finset.sum_congr rfl fun τ _ => bitSatProb_eq_sum I τ
    _ = ∑ c : I.Constraint, ∑ τ : Var → Bool,
          if I.bitAccepts τ c then ((I.weight.p c : ℝ)) else 0 := Finset.sum_comm
    _ = ∑ c : I.Constraint, ((I.weight.p c : ℝ)) * ((Fintype.card (Var → Bool) : ℝ) / 2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [sum_indicator_bitAccepts I c, card_bitAccepts_eq_half I c (h c).1 (h c).2.1]
    _ = (Fintype.card (Var → Bool) : ℝ) / 2 := by
        rw [← Finset.sum_mul, sum_weight_eq_one, one_mul]

/-- **A random assignment satisfies half of the equations in expectation** (§5, item 2). -/
theorem avgBitSatProb_eq_half (I : WeightedMax3Lin Var) (h : HasDistinctVars I) :
    avgBitSatProb I = 1 / 2 := by
  have hpos : (0 : ℝ) < (Fintype.card (Var → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Var → Bool)
  rw [avgBitSatProb, sum_bitSatProb_eq I h]
  field_simp

/-- Arithmetic step of `half_le_bitValue`, isolated. -/
theorem half_le_of_sum_le {N v : ℝ} (hN : 0 < N) (h : N / 2 ≤ N * v) : 1 / 2 ≤ v := by
  nlinarith

/-- **Hence `1/2 ≤ bitValue` for every instance**: the interesting threshold for 3Lin is
`1/2 + something`, which is exactly the shape §5, item 2 asserts. -/
theorem half_le_bitValue (I : WeightedMax3Lin Var) (h : HasDistinctVars I) :
    1 / 2 ≤ I.bitValue := by
  have hpos : (0 : ℝ) < (Fintype.card (Var → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Var → Bool)
  have hle : (∑ τ : Var → Bool, I.bitSatProb τ) ≤ ∑ _τ : Var → Bool, I.bitValue :=
    Finset.sum_le_sum fun τ _ => I.bitSatProb_le_bitValue τ
  rw [sum_bitSatProb_eq I h, Finset.sum_const, nsmul_eq_mul] at hle
  exact half_le_of_sum_le hpos (by simpa using hle)

end Weighted

/-! ## The random-assignment baseline for the unweighted `F₂` carrier

`UniqueGames.DKKMS.ThreeLin` stores each equation as a `Finset` of exactly three variables, so
distinctness is built in and no hypothesis is needed.  The gap problem below uses the more
permissive `Max3Lin` (supports of size one to three), whose baseline is proved in the same way.
-/

section Unweighted

open Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [Fintype E]

/-- Flip one variable of an `F₂` assignment: the additive avatar of `flipCoord`. -/
def flipVar (i : ι) (x : UniqueGames.DKKMS.ThreeLin.Space ι) : UniqueGames.DKKMS.ThreeLin.Space ι :=
  Function.update x i (x i + 1)

omit [Fintype ι] in
/-- At the flipped variable, `flipVar` adds `1`. -/
@[simp] theorem flipVar_apply_self (i : ι) (x : UniqueGames.DKKMS.ThreeLin.Space ι) :
    flipVar i x i = x i + 1 := by
  simp [flipVar]

omit [Fintype ι] in
/-- Away from the flipped variable, `flipVar` changes nothing. -/
theorem flipVar_apply_of_ne {i j : ι} (h : j ≠ i) (x : UniqueGames.DKKMS.ThreeLin.Space ι) :
    flipVar i x j = x j := by
  simp [flipVar, Function.update_of_ne h]

/-- `F₂` has characteristic `2`: adding `1` twice is the identity. -/
theorem add_one_add_one (a : F2) : a + 1 + 1 = a := by
  revert a
  decide

omit [Fintype ι] in
/-- `flipVar i` is an involution, because `F₂` has characteristic `2`. -/
theorem flipVar_involutive (i : ι) :
    Function.Involutive (flipVar (ι := ι) i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst h
    rw [flipVar_apply_self, flipVar_apply_self, add_one_add_one]
  · rw [flipVar_apply_of_ne h, flipVar_apply_of_ne h]

omit [Fintype ι] in
/-- Flipping a variable of an equation changes the equation's left-hand side by `1`. -/
theorem sum_flipVar_of_mem {s : Finset ι} {i : ι} (hi : i ∈ s) (x : UniqueGames.DKKMS.ThreeLin.Space ι) :
    (∑ j ∈ s, flipVar i x j) = (∑ j ∈ s, x j) + 1 := by
  classical
  simp only [flipVar]
  rw [Finset.sum_update_of_mem hi, Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase s x hi]
  ring

/-- In `F₂`, adding `1` to one side of an equation negates it. -/
theorem add_one_eq_iff_ne (a b : F2) : a + 1 = b ↔ ¬ (a = b) := by
  revert a b
  decide

omit [Fintype E] in
/-- **The involution, `F₂` form.**  Flipping any variable of an equation flips the equation's
truth value. -/
theorem satisfies_flipVar_iff (inst : UniqueGames.DKKMS.ThreeLin ι E) {i : ι} {e : E}
    (hi : i ∈ inst.vars e) (x : UniqueGames.DKKMS.ThreeLin.Space ι) :
    inst.Satisfies (flipVar i x) e ↔ ¬ inst.Satisfies x e := by
  rw [UniqueGames.DKKMS.ThreeLin.satisfies_iff, UniqueGames.DKKMS.ThreeLin.satisfies_iff, sum_flipVar_of_mem hi]
  exact add_one_eq_iff_ne _ _

omit [Fintype E] in
open Classical in
/-- **`Pr_x[x_i + x_j + x_k = b] = 1/2`**: exactly half the `F₂` assignments satisfy a given
equation.  Distinctness of the three variables is automatic here — `inst.vars e` is a
`Finset`. -/
theorem two_mul_card_satisfies (inst : UniqueGames.DKKMS.ThreeLin ι E) (e : E) :
    2 * (Finset.univ.filter fun x : UniqueGames.DKKMS.ThreeLin.Space ι => inst.Satisfies x e).card
      = Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) :=
  two_mul_card_filter_of_flipping _ (flipVar (inst.repr e)) (flipVar_involutive _)
    (satisfies_flipVar_iff inst (inst.repr_mem e))

omit [Fintype E] in
open Classical in
/-- `two_mul_card_satisfies` over the reals. -/
theorem card_satisfies_eq_half (inst : UniqueGames.DKKMS.ThreeLin ι E) (e : E) :
    ((Finset.univ.filter fun x : UniqueGames.DKKMS.ThreeLin.Space ι => inst.Satisfies x e).card : ℝ)
      = (Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ) / 2 := by
  have h := two_mul_card_satisfies inst e
  have h' : (2 : ℝ)
      * ((Finset.univ.filter fun x : UniqueGames.DKKMS.ThreeLin.Space ι => inst.Satisfies x e).card : ℝ)
      = (Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) h
  linarith

open Classical in
/-- The satisfied fraction written as a sum of indicators over the equations. -/
theorem satFrac_eq_sum (inst : UniqueGames.DKKMS.ThreeLin ι E) (x : UniqueGames.DKKMS.ThreeLin.Space ι) :
    inst.satFrac x
      = (∑ e : E, if inst.Satisfies x e then (1 : ℝ) else 0) / (Fintype.card E : ℝ) := by
  rw [UniqueGames.DKKMS.ThreeLin.satFrac, Finset.card_filter]
  push_cast
  rfl

/-- **The expectation of `satFrac` over a uniformly random `F₂` assignment.** -/
def avgSatFrac (inst : UniqueGames.DKKMS.ThreeLin ι E) : ℝ :=
  (∑ x : UniqueGames.DKKMS.ThreeLin.Space ι, inst.satFrac x)
    / (Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ)

open Boolean
open Classical in
/-- **A random assignment satisfies half of the equations in expectation** (§5, item 2), in
unnormalized form, for the `F₂` carrier. -/
theorem sum_satFrac_eq [Nonempty E] (inst : UniqueGames.DKKMS.ThreeLin ι E) :
    (∑ x : UniqueGames.DKKMS.ThreeLin.Space ι, inst.satFrac x)
      = (Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ) / 2 := by
  have hE : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
  have hswap : (∑ x : UniqueGames.DKKMS.ThreeLin.Space ι, ∑ e : E,
        if inst.Satisfies x e then (1 : ℝ) else 0)
      = (Fintype.card E : ℝ) * ((Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ) / 2) := by
    rw [Finset.sum_comm]
    have hterm : ∀ e : E, (∑ x : UniqueGames.DKKMS.ThreeLin.Space ι,
        if inst.Satisfies x e then (1 : ℝ) else 0)
        = (Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ) / 2 := by
      intro e
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_satisfies_eq_half inst e]
    rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  calc (∑ x : UniqueGames.DKKMS.ThreeLin.Space ι, inst.satFrac x)
      = ∑ x : UniqueGames.DKKMS.ThreeLin.Space ι,
          (∑ e : E, if inst.Satisfies x e then (1 : ℝ) else 0) / (Fintype.card E : ℝ) :=
        Finset.sum_congr rfl fun x _ => satFrac_eq_sum inst x
    _ = (∑ x : UniqueGames.DKKMS.ThreeLin.Space ι, ∑ e : E,
          if inst.Satisfies x e then (1 : ℝ) else 0) / (Fintype.card E : ℝ) := by
        rw [Finset.sum_div]
    _ = (Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ) / 2 := by
        rw [hswap]
        field_simp

/-- **A random assignment satisfies half of the equations in expectation** (§5, item 2). -/
theorem avgSatFrac_eq_half [Nonempty E] (inst : UniqueGames.DKKMS.ThreeLin ι E) :
    avgSatFrac inst = 1 / 2 := by
  have hpos : (0 : ℝ) < (Fintype.card (UniqueGames.DKKMS.ThreeLin.Space ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := UniqueGames.DKKMS.ThreeLin.Space ι)
  rw [avgSatFrac, sum_satFrac_eq inst]
  field_simp

/-- **Hence some assignment satisfies at least half the equations.**  This is what makes
`1/2` — and not `0` — the baseline against which the gap problem below is stated. -/
theorem exists_half_le_satFrac [Nonempty E] (inst : UniqueGames.DKKMS.ThreeLin ι E) :
    ∃ x : UniqueGames.DKKMS.ThreeLin.Space ι, 1 / 2 ≤ inst.satFrac x := by
  have hsum : (∑ _x : UniqueGames.DKKMS.ThreeLin.Space ι, (1 : ℝ) / 2)
      ≤ ∑ x : UniqueGames.DKKMS.ThreeLin.Space ι, inst.satFrac x := by
    rw [sum_satFrac_eq inst, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring_nf
    exact le_refl _
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨x, hx⟩

end Unweighted

/-! ## The gap problem at the `1/2 + 1/poly n` threshold

The source-paper 3Lin problem has `m` linear equations over `n` Boolean variables, with each
equation using a nonempty support of at most three variables.  The `≤ 3` support is important:
the Hadamard composition can query the same right codeword position twice when the transposed
edge map sends a query to zero.  Requiring exactly three distinct variables would exclude
that source case, so the carrier below records the source arity directly.
-/

/-- A finite 3-Lin instance over `F₂` with nonempty supports of size at most three. -/
structure Max3Lin (ι E : Type*) [DecidableEq ι] where
  /-- The variables occurring in each equation. -/
  vars : E → Finset ι
  /-- Every equation has at least one variable. -/
  vars_nonempty : ∀ e, (vars e).Nonempty
  /-- Every equation has at most three distinct variables. -/
  card_vars_le : ∀ e, (vars e).card ≤ 3
  /-- The right-hand side of each equation. -/
  rhs : E → F2

namespace Max3Lin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [Fintype E]

/-- The ambient assignment space. -/
abbrev Space (ι : Type*) := ι → F2

/-- Satisfaction of the linear equation carried by `e`. -/
def Satisfies (inst : Max3Lin ι E) (x : Space ι) (e : E) : Prop :=
  (∑ i ∈ inst.vars e, x i) = inst.rhs e

/-- The fraction of equations satisfied by an assignment. -/
noncomputable def satFrac (inst : Max3Lin ι E) (x : Space ι) : ℝ := by
  classical
  exact ((Finset.univ.filter fun e => inst.Satisfies x e).card : ℝ) / (Fintype.card E : ℝ)

omit [Fintype ι] [Fintype E] in
/-- Flipping any supported coordinate flips the equation's truth value. -/
theorem satisfies_flipVar_iff (inst : Max3Lin ι E) {i : ι} {e : E}
    (hi : i ∈ inst.vars e) (x : Space ι) :
    inst.Satisfies (flipVar i x) e ↔ ¬ inst.Satisfies x e := by
  rw [Satisfies, Satisfies, sum_flipVar_of_mem hi, add_one_eq_iff_ne]

omit [Fintype E] in
open Classical in
/-- Exactly half of the assignments satisfy any nonempty-support equation. -/
theorem two_mul_card_satisfies (inst : Max3Lin ι E) (e : E) :
    2 * (Finset.univ.filter fun x : Space ι => inst.Satisfies x e).card
      = Fintype.card (Space ι) := by
  exact two_mul_card_filter_of_flipping _ (flipVar (inst.vars_nonempty e).choose)
    (flipVar_involutive _) (inst.satisfies_flipVar_iff (inst.vars_nonempty e).choose_spec)

omit [Fintype E] in
open Classical in
/-- The preceding count identity over the reals. -/
theorem card_satisfies_eq_half (inst : Max3Lin ι E) (e : E) :
    ((Finset.univ.filter fun x : Space ι => inst.Satisfies x e).card : ℝ)
      = (Fintype.card (Space ι) : ℝ) / 2 := by
  have h := two_mul_card_satisfies inst e
  have h' : (2 : ℝ)
      * ((Finset.univ.filter fun x : Space ι => inst.Satisfies x e).card : ℝ)
      = (Fintype.card (Space ι) : ℝ) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) h
  linarith

omit [Fintype ι] in
open Classical in
/-- The satisfied fraction as an equation-indicator average. -/
theorem satFrac_eq_sum (inst : Max3Lin ι E) (x : Space ι) :
    inst.satFrac x
      = (∑ e : E, if inst.Satisfies x e then (1 : ℝ) else 0) / (Fintype.card E : ℝ) := by
  rw [satFrac, Finset.card_filter]
  push_cast
  rfl

/-- The expectation of the satisfied fraction under a uniform assignment. -/
noncomputable def avgSatFrac (inst : Max3Lin ι E) : ℝ :=
  (∑ x : Space ι, inst.satFrac x) / (Fintype.card (Space ι) : ℝ)

open Classical in
/-- A uniform assignment satisfies half the equations in expectation. -/
theorem sum_satFrac_eq [Nonempty E] (inst : Max3Lin ι E) :
    (∑ x : Space ι, inst.satFrac x)
      = (Fintype.card (Space ι) : ℝ) / 2 := by
  have hswap : (∑ x : Space ι, ∑ e : E,
        if inst.Satisfies x e then (1 : ℝ) else 0)
      = (Fintype.card E : ℝ) * ((Fintype.card (Space ι) : ℝ) / 2) := by
    rw [Finset.sum_comm]
    have hterm : ∀ e : E, (∑ x : Space ι,
        if inst.Satisfies x e then (1 : ℝ) else 0)
        = (Fintype.card (Space ι) : ℝ) / 2 := by
      intro e
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_satisfies_eq_half inst e]
    rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  calc
    (∑ x : Space ι, inst.satFrac x)
      = ∑ x : Space ι,
          (∑ e : E, if inst.Satisfies x e then (1 : ℝ) else 0) / (Fintype.card E : ℝ) :=
        Finset.sum_congr rfl fun x _ => satFrac_eq_sum inst x
    _ = (∑ x : Space ι, ∑ e : E,
          if inst.Satisfies x e then (1 : ℝ) else 0) / (Fintype.card E : ℝ) := by
        rw [Finset.sum_div]
    _ = (Fintype.card (Space ι) : ℝ) / 2 := by
        rw [hswap]
        field_simp

open Classical in
/-- The average is exactly one half. -/
theorem avgSatFrac_eq_half [Nonempty E] (inst : Max3Lin ι E) :
    avgSatFrac inst = 1 / 2 := by
  have hpos : (0 : ℝ) < (Fintype.card (Space ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Space ι)
  rw [avgSatFrac, sum_satFrac_eq inst]
  field_simp

open Boolean
open Classical in
/-- Some assignment satisfies at least half of the equations. -/
theorem exists_half_le_satFrac [Nonempty E] (inst : Max3Lin ι E) :
    ∃ x : Space ι, 1 / 2 ≤ inst.satFrac x := by
  have hsum : (∑ _x : Space ι, (1 : ℝ) / 2)
      ≤ ∑ x : Space ι, inst.satFrac x := by
    rw [sum_satFrac_eq inst, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring_nf
    exact le_refl _
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨x, hx⟩

end Max3Lin

/-! ### Canonical finite-carrier presentation

The Hadamard test is naturally indexed by finite inductive types rather than `Fin` types.  The
reindexing below (`Max3Lin.toFin`, used by `BundledThreeLin.ofMax3Lin`) presents such an
instance with `Fin`-indexed variables and equations and preserves its satisfied fraction. -/

namespace Max3Lin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [Fintype E]

/-- Reindex the variables and equations of a finite `Max3Lin` instance by canonical `Fin` types. -/
def toFin (I : Max3Lin ι E) :
    Max3Lin (Fin (Fintype.card ι)) (Fin (Fintype.card E)) where
  vars e :=
    Finset.map (Fintype.equivFin ι).toEmbedding
      (I.vars ((Fintype.equivFin E).symm e))
  vars_nonempty e :=
    (I.vars_nonempty ((Fintype.equivFin E).symm e)).map
  card_vars_le e := by
    rw [Finset.card_map]
    exact I.card_vars_le _
  rhs e := I.rhs ((Fintype.equivFin E).symm e)

/-- Transport an assignment along the canonical variable equivalence. -/
def toFinAssignment (x : ι → F2) :
    Fin (Fintype.card ι) → F2 :=
  fun i => x ((Fintype.equivFin ι).symm i)

/-- Transport a `Fin`-indexed assignment back to the original finite variable carrier. -/
def fromFinAssignment (y : Fin (Fintype.card ι) → F2) : ι → F2 :=
  fun i => y (Fintype.equivFin ι i)

lemma satisfies_toFin_iff (I : Max3Lin ι E) (x : ι → F2)
    (e : Fin (Fintype.card E)) :
    (I.toFin).Satisfies (toFinAssignment x) e ↔
      I.Satisfies x ((Fintype.equivFin E).symm e) := by
  unfold Max3Lin.Satisfies toFin toFinAssignment
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

lemma satFrac_toFin (I : Max3Lin ι E) (x : ι → F2) :
    (I.toFin).satFrac (toFinAssignment x) = I.satFrac x := by
  classical
  rw [satFrac_eq_sum, satFrac_eq_sum]
  calc
    (∑ e : Fin (Fintype.card E),
        if (I.toFin).Satisfies (toFinAssignment x) e then (1 : ℝ) else 0) /
        (Fintype.card (Fin (Fintype.card E)) : ℝ) =
      (∑ e : Fin (Fintype.card E),
        if (I.toFin).Satisfies (toFinAssignment x) e then (1 : ℝ) else 0) /
        (Fintype.card E : ℝ) := by simp
    _ = (∑ e : E, if I.Satisfies x e then (1 : ℝ) else 0) /
        (Fintype.card E : ℝ) := by
          congr 1
          exact Fintype.sum_equiv
            (Fintype.equivFin E).symm
            (fun e => if (I.toFin).Satisfies (toFinAssignment x) e then (1 : ℝ) else 0)
            (fun e => if I.Satisfies x e then (1 : ℝ) else 0)
            (fun e => by
              rw [satisfies_toFin_iff])

lemma satFrac_toFin_fromFinAssignment (I : Max3Lin ι E)
    (y : Fin (Fintype.card ι) → F2) :
    (I.toFin).satFrac y = I.satFrac (fromFinAssignment y) := by
  have h := satFrac_toFin I (fromFinAssignment y)
  have hy : toFinAssignment (fromFinAssignment y) = y := by
    funext i
    simp [toFinAssignment, fromFinAssignment]
  rw [hy] at h
  exact h

end Max3Lin

/-! ## The Hadamard edge test

The completeness calculation for the composition of a linear Label-Cover edge with the
Hadamard code is finite algebra, independent of the Fourier soundness estimate.  The edge map
is written as a matrix (`edgeMapApply`) so that its transpose action on query vectors
(`edgeDualQuery`) is available for the Hadamard pairing.
-/

namespace HadamardThreeLin

open PCP
open Boolean.CubeFourier Boolean

/-- Applying a finite `F₂` edge matrix to a right label. -/
def edgeMapApply {l r : ℕ} (A : Matrix (Fin l) (Fin r) F2)
    (y : Fin r → F2) : Fin l → F2 :=
  fun i => ∑ j, A i j * y j

/-- The transpose action on a left Hadamard query. -/
def edgeDualQuery {l r : ℕ} (A : Matrix (Fin l) (Fin r) F2)
    (α : Fin l → F2) : Fin r → F2 :=
  fun j => ∑ i, A i j * α i

lemma hadamardAddQuery {n : ℕ} (a q₁ q₂ : Fin n → F2) :
    Codes.Hadamard.hadamard a (q₁ + q₂) =
      Codes.Hadamard.hadamard a q₁ + Codes.Hadamard.hadamard a q₂ := by
  unfold Codes.Hadamard.hadamard
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma hadamardAddCode {n : ℕ} (a₁ a₂ q : Fin n → F2) :
    Codes.Hadamard.hadamard (a₁ + a₂) q =
      Codes.Hadamard.hadamard a₁ q + Codes.Hadamard.hadamard a₂ q := by
  unfold Codes.Hadamard.hadamard
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma hadamardEdgePairing {l r : ℕ}
    (A : Matrix (Fin l) (Fin r) F2) (y : Fin r → F2) (α : Fin l → F2) :
    Codes.Hadamard.hadamard (edgeMapApply A y) α =
      Codes.Hadamard.hadamard y (edgeDualQuery A α) := by
  unfold Codes.Hadamard.hadamard edgeMapApply edgeDualQuery
  calc
    (∑ i, α i * ∑ j, A i j * y j) =
        ∑ i, ∑ j, α i * (A i j * y j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, α i * (A i j * y j) := by
      rw [Finset.sum_comm]
    _ = ∑ j, (∑ i, A i j * α i) * y j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring

lemma charTwoZsmul (z : F2) : (2 : Int) • z = 0 := by
  rw [two_zsmul]
  have htwo : (2 : F2) = 0 := by decide
  calc
    z + z = 2 * z := by rw [two_mul]
    _ = 0 := by rw [htwo, zero_mul]

/-- **Hadamard edge completeness.**  If `x = A y + b`, the three queried Hadamard values obey
the affine equation used by the linear Label-Cover-to-3Lin composition. -/
theorem hadamardEdgeCompleteness {l r : ℕ}
    (A : Matrix (Fin l) (Fin r) F2)
    (b x : Fin l → F2) (y : Fin r → F2)
    (α : Fin l → F2) (β : Fin r → F2)
    (hxy : x = edgeMapApply A y + b) :
    Codes.Hadamard.hadamard x α
      + Codes.Hadamard.hadamard y β
      + Codes.Hadamard.hadamard y (β + edgeDualQuery A α) =
        Codes.Hadamard.hadamard b α := by
  rw [hxy, hadamardAddCode, hadamardAddQuery, hadamardEdgePairing]
  abel_nf
  simp only [charTwoZsmul, zero_add, add_zero]

/-! ### Fourier characters for the affine Hadamard test

The next lemmas are the finite algebra used by the soundness half of the linear
Label-Cover composition.  A Boolean cube point is converted to `F₂` before applying a
Hadamard pairing, and a frequency set is converted back to its Boolean support.  The
affine offset is retained throughout: its character is the `+ b` in the left frequency.
-/

/-- The bit `b` as an element of `F₂` (`true ↦ 1`). -/
def boolToF2 (b : Bool) : F2 := if b then 1 else 0

/-- An element of `F₂` as a bit (`1 ↦ true`). -/
def f2ToBool (x : F2) : Bool := decide (x = 1)

/-- The `±1` character of `F₂`: `f2Sign 0 = 1` and `f2Sign 1 = -1`. -/
def f2Sign (x : F2) : ℝ := signOf (f2ToBool x)

/-- Coordinatewise `boolToF2` on Boolean cube points. -/
def boolToF2Cube {n : ℕ} (x : Fin n → Bool) : Fin n → F2 :=
  fun i => boolToF2 (x i)

/-- Coordinatewise `f2ToBool` on `F₂` vectors. -/
def f2ToBoolCube {n : ℕ} (x : Fin n → F2) : Fin n → Bool :=
  fun i => f2ToBool (x i)

/-- The set of coordinates at which a Boolean vector is `true`. -/
def boolSupport {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w i = true)

/-- The `F₂` indicator vector of a set of coordinates. -/
def finsetIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → F2 :=
  fun i => if i ∈ S then 1 else 0

lemma f2_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma f2Sign_add (x y : F2) :
    f2Sign (x + y) = f2Sign x * f2Sign y := by
  rcases f2_zero_or_one x with rfl | rfl <;>
    rcases f2_zero_or_one y with rfl | rfl <;>
    simp [f2Sign, f2ToBool, signOf]

lemma f2Sign_sum {n : ℕ} (S : Finset (Fin n)) (v : Fin n → F2) :
    f2Sign (S.sum v) = S.prod (fun i => f2Sign (v i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [f2Sign, f2ToBool, signOf]
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, f2Sign_add, ih]

lemma hadamard_indicator_eq_sum {n : ℕ} (S : Finset (Fin n)) (v : Fin n → F2) :
    Codes.Hadamard.hadamard v (finsetIndicator S) = S.sum v := by
  unfold Codes.Hadamard.hadamard finsetIndicator
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

lemma chiB_f2ToBoolCube_eq_sign_hadamard {n : ℕ} (S : Finset (Fin n)) (v : Fin n → F2) :
    chiB S (f2ToBoolCube v) =
      f2Sign (Codes.Hadamard.hadamard v (finsetIndicator S)) := by
  rw [hadamard_indicator_eq_sum, f2Sign_sum]
  rfl

lemma boolToF2_f2ToBool (x : F2) :
    boolToF2 (f2ToBool x) = x := by
  rcases f2_zero_or_one x with rfl | rfl <;> decide

lemma f2ToBool_boolToF2 (b : Bool) :
    f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

lemma boolToF2Cube_f2ToBoolCube {n : ℕ} (x : Fin n → F2) :
    boolToF2Cube (f2ToBoolCube x) = x := by
  funext i
  exact boolToF2_f2ToBool (x i)

lemma f2ToBoolCube_boolToF2Cube {n : ℕ} (x : Fin n → Bool) :
    f2ToBoolCube (boolToF2Cube x) = x := by
  funext i
  exact f2ToBool_boolToF2 (x i)

lemma boolToF2Cube_boolCubeMul {n : ℕ} (u v : Fin n → Bool) :
    boolToF2Cube (PCP.BoolCube.mul u v) = boolToF2Cube u + boolToF2Cube v := by
  funext i
  cases hu : u i <;> cases hv : v i <;>
    simp [PCP.BoolCube.mul, Bool.xor, boolToF2Cube, boolToF2, hu, hv];
      decide

lemma f2_add_self (z : F2) : z + z = 0 := by
  rcases f2_zero_or_one z with rfl | rfl <;> decide

lemma finsetIndicator_boolSupport {n : ℕ} (w : Fin n → Bool) :
    finsetIndicator (boolSupport w) = boolToF2Cube w := by
  funext i
  cases h : w i <;>
    simp [finsetIndicator, boolSupport, boolToF2Cube, boolToF2, h]

lemma chiB_support_eq_sign_hadamard {n : ℕ} (w x : Fin n → Bool) :
    chiB (boolSupport w) x =
      f2Sign (Codes.Hadamard.hadamard (boolToF2Cube w) (boolToF2Cube x)) := by
  have h := chiB_f2ToBoolCube_eq_sign_hadamard
    (S := boolSupport w) (v := boolToF2Cube x)
  rw [f2ToBoolCube_boolToF2Cube] at h
  rw [finsetIndicator_boolSupport] at h
  rw [h]
  unfold Codes.Hadamard.hadamard
  apply congrArg f2Sign
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The transpose action `α ↦ Aᵀ α` of an edge matrix on a Boolean left query, as a Boolean
right query. -/
def matrixQueryApply {l r : ℕ} (A : Matrix (Fin l) (Fin r) F2)
    (α : Fin l → Bool) : Fin r → Bool :=
  f2ToBoolCube (edgeDualQuery A (boolToF2Cube α))

/-- The image `A 1_S` of a right frequency set `S`, as a Boolean left frequency. -/
def matrixFrequencyApply {l r : ℕ} (A : Matrix (Fin l) (Fin r) F2)
    (S : Finset (Fin r)) : Fin l → Bool :=
  f2ToBoolCube (edgeMapApply A (finsetIndicator S))

/-- The affine image `A 1_S + b` of a right frequency set `S`, as a Boolean left frequency. -/
def matrixFrequencyAffineApply {l r : ℕ} (A : Matrix (Fin l) (Fin r) F2)
    (b : Fin l → F2) (S : Finset (Fin r)) : Fin l → Bool :=
  f2ToBoolCube (edgeMapApply A (finsetIndicator S) + b)

lemma hadamard_comm {n : ℕ} (u v : Fin n → F2) :
    Codes.Hadamard.hadamard u v = Codes.Hadamard.hadamard v u := by
  unfold Codes.Hadamard.hadamard
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma matrixQuery_char {l r : ℕ} (A : Matrix (Fin l) (Fin r) F2)
    (S : Finset (Fin r)) (α : Fin l → Bool) :
    chiB S (matrixQueryApply A α) =
      chiB (boolSupport (matrixFrequencyApply A S)) α := by
  calc
    chiB S (matrixQueryApply A α) =
        f2Sign (Codes.Hadamard.hadamard
          (edgeDualQuery A (boolToF2Cube α)) (finsetIndicator S)) := by
            exact chiB_f2ToBoolCube_eq_sign_hadamard S _
    _ = f2Sign (Codes.Hadamard.hadamard
          (finsetIndicator S) (edgeDualQuery A (boolToF2Cube α))) := by
            rw [hadamard_comm]
    _ = f2Sign (Codes.Hadamard.hadamard
          (edgeMapApply A (finsetIndicator S)) (boolToF2Cube α)) := by
            rw [hadamardEdgePairing]
    _ = chiB (boolSupport (matrixFrequencyApply A S)) α := by
            rw [chiB_support_eq_sign_hadamard]
            rw [matrixFrequencyApply, boolToF2Cube_f2ToBoolCube]

lemma affine_char {l r : ℕ} (A : Matrix (Fin l) (Fin r) F2)
    (b : Fin l → F2) (S : Finset (Fin r)) (α : Fin l → Bool) :
    chiB S (matrixQueryApply A α) *
        f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α)) =
      chiB (boolSupport (matrixFrequencyAffineApply A b S)) α := by
  rw [matrixQuery_char, chiB_support_eq_sign_hadamard]
  rw [matrixFrequencyApply, boolToF2Cube_f2ToBoolCube]
  rw [← f2Sign_add]
  rw [← hadamardAddCode]
  rw [chiB_support_eq_sign_hadamard]
  rw [matrixFrequencyAffineApply, boolToF2Cube_f2ToBoolCube]

lemma chiB_mul_cube {n : ℕ} (S : Finset (Fin n))
    (x y : PCP.BoolCube (Fin n)) :
    chiB S (PCP.BoolCube.mul x y) = chiB S x * chiB S y := by
  rw [chiB_apply, chiB_apply, chiB_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases hx : x i <;> cases hy : y i <;>
    simp [PCP.BoolCube.mul, Bool.xor, signOf, hx, hy]

lemma edge_test_expand {l r : ℕ}
    (A : Matrix (Fin l) (Fin r) F2) (b : Fin l → F2)
    (L : PCP.BoolCube (Fin l) → ℝ) (R : PCP.BoolCube (Fin r) → ℝ)
    (α : PCP.BoolCube (Fin l)) (β : PCP.BoolCube (Fin r)) :
    L α * R β * R (PCP.BoolCube.mul β (matrixQueryApply A α)) *
        f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α)) =
      ∑ S : Finset (Fin r),
        fourierCoeff R S * (R β * chiB S β) *
          (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α) := by
  calc
    L α * R β * R (PCP.BoolCube.mul β (matrixQueryApply A α)) *
        f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α)) =
      (L α * R β *
        (∑ S : Finset (Fin r), fourierCoeff R S *
          chiB S (PCP.BoolCube.mul β (matrixQueryApply A α)))) *
        f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α)) := by
          rw [← fourier_inversion R (PCP.BoolCube.mul β (matrixQueryApply A α))]
    _ = (L α * R β *
        f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α))) *
        (∑ S : Finset (Fin r), fourierCoeff R S *
          chiB S (PCP.BoolCube.mul β (matrixQueryApply A α))) := by ring
    _ = ∑ S : Finset (Fin r),
        (L α * R β * f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α))) *
          (fourierCoeff R S * chiB S (PCP.BoolCube.mul β (matrixQueryApply A α))) := by
          rw [Finset.mul_sum]
    _ = ∑ S : Finset (Fin r),
        fourierCoeff R S * (R β * chiB S β) *
          (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α) := by
      apply Finset.sum_congr rfl
      intro S hS
      calc
        (L α * R β * f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α))) *
          (fourierCoeff R S * chiB S (PCP.BoolCube.mul β (matrixQueryApply A α))) =
            fourierCoeff R S * (R β * chiB S β) *
              (L α * (chiB S (matrixQueryApply A α) *
                f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α)))) := by
                    rw [chiB_mul_cube]
                    ring
        _ = fourierCoeff R S * (R β * chiB S β) *
              (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α) := by
                    rw [affine_char]

/-- The correlation of the affine Hadamard test on one edge: the expectation over uniform `α`, `β`
of `L α · R β · R (β ⊕ Aᵀ α) · (-1)^⟨b, α⟩`. -/
noncomputable def edgeCorrelation {l r : ℕ}
    (A : Matrix (Fin l) (Fin r) F2) (b : Fin l → F2)
    (L : PCP.BoolCube (Fin l) → ℝ) (R : PCP.BoolCube (Fin r) → ℝ) : ℝ :=
  expect (fun α => expect (fun β =>
    L α * R β * R (PCP.BoolCube.mul β (matrixQueryApply A α)) *
      f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α))))

theorem edgeCorrelation_eq_fourierSum {l r : ℕ}
    (A : Matrix (Fin l) (Fin r) F2) (b : Fin l → F2)
    (L : PCP.BoolCube (Fin l) → ℝ) (R : PCP.BoolCube (Fin r) → ℝ) :
    edgeCorrelation A b L R =
      ∑ S : Finset (Fin r), (fourierCoeff R S) ^ 2 *
        fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S)) := by
  unfold edgeCorrelation
  calc
    expect (fun α => expect (fun β =>
        L α * R β * R (PCP.BoolCube.mul β (matrixQueryApply A α)) *
          f2Sign (Codes.Hadamard.hadamard b (boolToF2Cube α)))) =
      expect (fun α => expect (fun β =>
        ∑ S : Finset (Fin r), fourierCoeff R S * (R β * chiB S β) *
          (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α))) := by
          apply congrArg
          funext α
          apply congrArg
          funext β
          exact edge_test_expand A b L R α β
    _ = expect (fun α => ∑ S : Finset (Fin r),
        expect (fun β => fourierCoeff R S * (R β * chiB S β) *
          (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α))) := by
          apply congrArg
          funext α
          simpa using
            (expect_sum (I := Fin r)
              (T := (Finset.univ : Finset (Finset (Fin r))))
              (fun S => fun β => fourierCoeff R S * (R β * chiB S β) *
                (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α)))
    _ = ∑ S : Finset (Fin r), expect (fun α =>
        expect (fun β => fourierCoeff R S * (R β * chiB S β) *
          (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α))) := by
          simpa using
            (expect_sum (I := Fin l)
              (T := (Finset.univ : Finset (Finset (Fin r))))
              (fun S => fun α => expect (fun β => fourierCoeff R S *
                (R β * chiB S β) *
                (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α))))
    _ = ∑ S : Finset (Fin r), expect (fun α =>
        (fourierCoeff R S) ^ 2 *
          (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α)) := by
          apply Finset.sum_congr rfl
          intro S hS
          congr 1
          funext α
          calc
            expect (fun β => fourierCoeff R S * (R β * chiB S β) *
                (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α)) =
              expect (fun β => (fourierCoeff R S *
                (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α)) *
                  (R β * chiB S β)) := by
                    apply congrArg
                    funext β
                    ring
            _ = (fourierCoeff R S *
                (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α)) *
                  expect (fun β => R β * chiB S β) := by
                    rw [expect_const_mul]
            _ = (fourierCoeff R S) ^ 2 *
                (L α * chiB (boolSupport (matrixFrequencyAffineApply A b S)) α) := by
                    rw [show expect (fun β => R β * chiB S β) =
                      fourierCoeff R S from rfl]
                    ring
    _ = ∑ S : Finset (Fin r), (fourierCoeff R S) ^ 2 *
          fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S)) := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [expect_const_mul]
          rfl

/-! ### Cauchy–Schwarz bound for the fixed-edge Fourier expansion -/

theorem edgeCorrelation_le_cauchy {l r : ℕ}
    (A : Matrix (Fin l) (Fin r) F2) (b : Fin l → F2)
    (L : PCP.BoolCube (Fin l) → ℝ) (R : PCP.BoolCube (Fin r) → ℝ) :
    edgeCorrelation A b L R ≤
      Real.sqrt (∑ S : Finset (Fin r),
        (fourierCoeff R S) ^ 2 *
          (fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S))) ^ 2) *
        Real.sqrt (∑ S : Finset (Fin r), (fourierCoeff R S) ^ 2) := by
  rw [edgeCorrelation_eq_fourierSum]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt
    (s := (Finset.univ : Finset (Finset (Fin r))))
    (f := fun S => fourierCoeff R S *
      fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S)))
    (g := fun S => fourierCoeff R S)
  calc
    (∑ S : Finset (Fin r), (fourierCoeff R S) ^ 2 *
        fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S))) =
      ∑ S : Finset (Fin r),
        (fourierCoeff R S *
          fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S))) *
          fourierCoeff R S := by
            apply Finset.sum_congr rfl
            intro S hS
            ring
    _ ≤ Real.sqrt (∑ S : Finset (Fin r),
        (fourierCoeff R S *
          fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S))) ^ 2) *
        Real.sqrt (∑ S : Finset (Fin r), (fourierCoeff R S) ^ 2) := by
          simpa using hcs
    _ = Real.sqrt (∑ S : Finset (Fin r),
        (fourierCoeff R S) ^ 2 *
          (fourierCoeff L (boolSupport (matrixFrequencyAffineApply A b S))) ^ 2) *
        Real.sqrt (∑ S : Finset (Fin r), (fourierCoeff R S) ^ 2) := by
          congr 2
          apply Finset.sum_congr rfl
          intro S hS
          ring

/-- The average of `edgeCorrelation` over the edges `e`, with tables `L (left e)` and
`R (right e)`. -/
noncomputable def edgeCorrelationAverage
    {X Y E : Type*} [Fintype E] {l r : ℕ} [Nonempty E]
    (left : E → X) (right : E → Y)
    (A : E → Matrix (Fin l) (Fin r) F2) (b : E → (Fin l → F2))
    (L : X → (Fin l → Bool) → ℝ) (R : Y → (Fin r → Bool) → ℝ) : ℝ :=
  (∑ e : E, edgeCorrelation (A e) (b e) (L (left e)) (R (right e))) /
    (Fintype.card E : ℝ)

theorem edgeCorrelationAverage_le_globalCauchy
    {X Y E : Type*} [Fintype E] [Nonempty E] {l r : ℕ}
    (left : E → X) (right : E → Y)
    (A : E → Matrix (Fin l) (Fin r) F2) (b : E → (Fin l → F2))
    (L : X → (Fin l → Bool) → ℝ) (R : Y → (Fin r → Bool) → ℝ) :
    edgeCorrelationAverage left right A b L R ≤
      (Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
        (fourierCoeff (R (right e)) S *
          fourierCoeff (L (left e))
            (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) ^ 2) *
        Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
          (fourierCoeff (R (right e)) S) ^ 2)) /
        (Fintype.card E : ℝ) := by
  unfold edgeCorrelationAverage
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt
    (s := (Finset.univ : Finset (E × Finset (Fin r))))
    (f := fun p =>
      fourierCoeff (R (right p.1)) p.2 *
        fourierCoeff (L (left p.1))
          (boolSupport (matrixFrequencyAffineApply (A p.1) (b p.1) p.2)))
    (g := fun p => fourierCoeff (R (right p.1)) p.2)
  have hmass :
      (∑ e : E, ∑ S : Finset (Fin r),
        fourierCoeff (R (right e)) S ^ 2 *
          fourierCoeff (L (left e))
            (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) ≤
      Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
        (fourierCoeff (R (right e)) S *
          fourierCoeff (L (left e))
            (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) ^ 2) *
        Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
          (fourierCoeff (R (right e)) S) ^ 2) := by
    calc
      (∑ e : E, ∑ S : Finset (Fin r),
          fourierCoeff (R (right e)) S ^ 2 *
            fourierCoeff (L (left e))
              (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) =
        ∑ p : E × Finset (Fin r),
          (fourierCoeff (R (right p.1)) p.2 *
            fourierCoeff (L (left p.1))
              (boolSupport (matrixFrequencyAffineApply (A p.1) (b p.1) p.2))) *
            fourierCoeff (R (right p.1)) p.2 := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro e he
              apply Finset.sum_congr rfl
              intro S hS
              ring
      _ ≤ Real.sqrt (∑ p : E × Finset (Fin r),
          (fourierCoeff (R (right p.1)) p.2 *
            fourierCoeff (L (left p.1))
              (boolSupport (matrixFrequencyAffineApply (A p.1) (b p.1) p.2))) ^ 2) *
          Real.sqrt (∑ p : E × Finset (Fin r),
            (fourierCoeff (R (right p.1)) p.2) ^ 2) := hcs
      _ = Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
          (fourierCoeff (R (right e)) S *
            fourierCoeff (L (left e))
              (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) ^ 2) *
          Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
            (fourierCoeff (R (right e)) S) ^ 2) := by
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    (∑ e : E, edgeCorrelation (A e) (b e) (L (left e)) (R (right e))) /
        (Fintype.card E : ℝ) =
      (∑ e : E, ∑ S : Finset (Fin r),
        (fourierCoeff (R (right e)) S) ^ 2 *
          fourierCoeff (L (left e))
            (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) /
        (Fintype.card E : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro e he
          rw [edgeCorrelation_eq_fourierSum]
    _ ≤ (Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
        (fourierCoeff (R (right e)) S *
          fourierCoeff (L (left e))
            (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) ^ 2) *
        Real.sqrt (∑ e : E, ∑ S : Finset (Fin r),
          (fourierCoeff (R (right e)) S) ^ 2)) /
        (Fintype.card E : ℝ) := by
          exact div_le_div_of_nonneg_right hmass (by positivity)

/-! ### Fourier-square mixtures of affine labelings

The squared Fourier coefficients of a Boolean Hadamard table form a probability distribution on its
frequency labels.  The next identities make the corresponding product distribution explicit.  This
is the averaging step in the soundness proof: its edge marginal is exactly the value of the affine
labeling induced by the selected frequencies.
-/

/-- Edge `e` is satisfied by the frequency labelings `U`, `V` when `U (left e)` is the support of
`A e · 1_{V (right e)} + b e`. -/
def affineSatisfies
    {X Y E : Type*} {l r : ℕ}
    (left : E → X) (right : E → Y)
    (A : E → Matrix (Fin l) (Fin r) F2) (b : E → (Fin l → F2))
    (U : X → Finset (Fin l)) (V : Y → Finset (Fin r)) (e : E) : Prop :=
  U (left e) =
    boolSupport (matrixFrequencyAffineApply (A e) (b e) (V (right e)))

/-- The fraction of edges satisfied (`affineSatisfies`) by the frequency labelings `U`, `V`. -/
noncomputable def affineSatFrac
    {X Y E : Type*} [Fintype E] {l r : ℕ}
    (left : E → X) (right : E → Y)
    (A : E → Matrix (Fin l) (Fin r) F2) (b : E → (Fin l → F2))
    (U : X → Finset (Fin l)) (V : Y → Finset (Fin r)) : ℝ := by
  classical
  exact ((Finset.univ.filter (affineSatisfies left right A b U V)).card : ℝ) /
    (Fintype.card E : ℝ)

/-! ### The F₂ source-value correspondence

The Hadamard composition takes as input the `F₂` specialization of a bundled linear projection game.
The source game is oriented from its left label space to its right label space, while the
Hadamard edge matrix maps the right-table frequency to the left-table frequency.  The correspondence
therefore swaps the source endpoints and retains the source's vertex-local admissibility test.
-/

/-- The finite-field specification used by the Hadamard source correspondence. -/
abbrev f2FiniteFieldSpec : FiniteFieldSpec where
  carrier := F2
  field := inferInstance
  fintype := inferInstance
  decEq := inferInstance

/-- Coordinate matrix of a linear map between finite `F₂` cubes. -/
def linearProjectionMatrix {kX kY : ℕ}
    (f : (Fin kX → F2) →ₗ[F2] (Fin kY → F2)) :
    Matrix (Fin kY) (Fin kX) F2 :=
  fun i j => f (Pi.single j 1) i

lemma linearProjectionMatrix_apply {kX kY : ℕ}
    (f : (Fin kX → F2) →ₗ[F2] (Fin kY → F2))
    (v : Fin kX → F2) :
    edgeMapApply (linearProjectionMatrix f) v = f v := by
  funext i
  unfold edgeMapApply linearProjectionMatrix
  have hrepr := (Pi.basisFun F2 (Fin kX)).sum_repr v
  have hmap := congrArg f hrepr
  rw [map_sum] at hmap
  have hi := congrFun hmap i
  simp only [Pi.basisFun_repr] at hi
  calc
    (∑ j, f (Pi.single j 1) i * v j) =
        ∑ j, v j * f (Pi.single j 1) i := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = f v i := by simpa using hi

/-! ### The finite Hadamard 3-Lin carrier

For an edge `e`, a left Hadamard query `α`, and a right query `β`, the composed equation
uses the left-table value at `α` and the two right-table values at `β` and
`β + (proj e)ᵀ α`.  When those right queries coincide, the two occurrences cancel in `F₂`,
so the support is a singleton rather than an artificially repeated variable.
-/

/-- The variables of the Hadamard 3Lin instance: a position `α` of the Hadamard table of a right
vertex `y` of the source game (`left`), or a position `β` of the table of a left vertex `x`
(`right`). -/
inductive HadamardTestVariable (G : BundledLinearProjectionGame f2FiniteFieldSpec) where
  | left (y : Fin G.nY) (α : Fin G.kY → Bool)
  | right (x : Fin G.nX) (β : Fin G.kX → Bool)
deriving DecidableEq, Fintype

/-- The variable carrier is the disjoint union of left and right Hadamard table positions. -/
def hadamardTestVariableEquiv
    (G : BundledLinearProjectionGame f2FiniteFieldSpec) :
    HadamardTestVariable G ≃
      (Fin G.nY × (Fin G.kY → Bool)) ⊕
        (Fin G.nX × (Fin G.kX → Bool)) where
  toFun
    | .left y α => Sum.inl (y, α)
    | .right x β => Sum.inr (x, β)
  invFun
    | Sum.inl yα => .left yα.1 yα.2
    | Sum.inr xβ => .right xβ.1 xβ.2
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

/-- The equations of the Hadamard 3Lin instance: an edge with a query pair `(α, β)`. -/
abbrev HadamardTestQuery (G : BundledLinearProjectionGame f2FiniteFieldSpec) :=
  Fin G.nE × ((Fin G.kY → Bool) × (Fin G.kX → Bool))

@[simp] theorem hadamardTestVariable_card
    (G : BundledLinearProjectionGame f2FiniteFieldSpec) :
    Fintype.card (HadamardTestVariable G) =
      G.nY * 2 ^ G.kY + G.nX * 2 ^ G.kX := by
  rw [Fintype.card_congr (hadamardTestVariableEquiv G), Fintype.card_sum]
  simp [Fintype.card_prod]

@[simp] theorem hadamardTestQuery_card
    (G : BundledLinearProjectionGame f2FiniteFieldSpec) :
    Fintype.card (HadamardTestQuery G) =
      G.nE * 2 ^ G.kY * 2 ^ G.kX := by
  simp [HadamardTestQuery, Fintype.card_prod]
  ring

/-- The second right-table query `β ⊕ Aᵀ α` of the test on edge `e`, where `A` is the matrix of
the edge's linear projection. -/
def hadamardTestRightQuery {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (e : Fin G.nE) (α : Fin G.kY → Bool) (β : Fin G.kX → Bool) : Fin G.kX → Bool :=
  PCP.BoolCube.mul β
    (matrixQueryApply (linearProjectionMatrix (G.proj e)) α)

/-- The support of the equation for `(e, α, β)`: the left position `α` and the right positions `β`
and `β ⊕ Aᵀ α`, the latter two dropped when they coincide (they cancel in `F₂`). -/
def hadamardTestVars {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (e : Fin G.nE) (α : Fin G.kY → Bool) (β : Fin G.kX → Bool) :
    Finset (HadamardTestVariable G) :=
  if _h : β = hadamardTestRightQuery e α β then
    {.left (G.game.right e) α}
  else
    {.left (G.game.right e) α,
      .right (G.game.left e) β,
      .right (G.game.left e) (hadamardTestRightQuery e α β)}

/-- The right-hand side `⟨offset e, α⟩` of the equation for `(e, α, β)`. -/
def hadamardTestRhs {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (e : Fin G.nE) (α : Fin G.kY → Bool) : F2 :=
  Codes.Hadamard.hadamard (G.offset e) (boolToF2Cube α)

/-- The 3Lin instance of the Hadamard composition: for each edge and query pair `(α, β)`, the
equation `T(y, α) + T(x, β) + T(x, β ⊕ Aᵀ α) = ⟨offset e, α⟩`, where `x`, `y` are the edge's
endpoints. -/
def hadamardTestInstance (G : BundledLinearProjectionGame f2FiniteFieldSpec) :
    Max3Lin (HadamardTestVariable G) (HadamardTestQuery G) where
  vars q := hadamardTestVars (G := G) q.1 q.2.1 q.2.2
  vars_nonempty q := by
    by_cases h : q.2.2 = hadamardTestRightQuery q.1 q.2.1 q.2.2
    · rw [hadamardTestVars, dite_eq_left h]
      exact Finset.singleton_nonempty _
    · rw [hadamardTestVars, dite_eq_right h]
      refine ⟨.left (G.game.right q.1) q.2.1, ?_⟩
      simp
  card_vars_le q := by
    by_cases h : q.2.2 = hadamardTestRightQuery q.1 q.2.1 q.2.2
    · rw [hadamardTestVars, dite_eq_left h]
      simp
    · rw [hadamardTestVars, dite_eq_right h]
      simp [h]
  rhs q := hadamardTestRhs (G := G) q.1 q.2.1

lemma f2Sign_zero : f2Sign (0 : F2) = 1 := by
  norm_num [f2Sign, f2ToBool, Boolean.CubeFourier.signOf]

lemma f2Sign_one : f2Sign (1 : F2) = -1 := by
  norm_num [f2Sign, f2ToBool, Boolean.CubeFourier.signOf]

lemma hadamardTestEqIndicatorSign (a b : F2) :
    (if a = b then (1 : ℝ) else 0) = (1 + f2Sign (a + b)) / 2 := by
  rcases f2_zero_or_one a with rfl | rfl <;>
    rcases f2_zero_or_one b with rfl | rfl <;>
    simp [f2Sign_add, f2Sign_zero, f2Sign_one]

lemma f2Sign_sq (z : F2) : f2Sign z * f2Sign z = 1 := by
  rcases f2_zero_or_one z with rfl | rfl <;>
    simp [f2Sign_zero, f2Sign_one]

/-- The `±1` table of the right-vertex Hadamard positions under an assignment `τ`. -/
def hadamardLeftSignTable {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (τ : HadamardTestVariable G → F2) :
    Fin G.nY → (Fin G.kY → Bool) → ℝ :=
  fun y α => f2Sign (τ (.left y α))

/-- The `±1` table of the left-vertex Hadamard positions under an assignment `τ`. -/
def hadamardRightSignTable {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (τ : HadamardTestVariable G → F2) :
    Fin G.nX → (Fin G.kX → Bool) → ℝ :=
  fun x β => f2Sign (τ (.right x β))

open Boolean
open Classical in
lemma hadamardTestSatisfiesIndicator
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (τ : HadamardTestVariable G → F2) (e : Fin G.nE)
    (α : Fin G.kY → Bool) (β : Fin G.kX → Bool) :
    (if (hadamardTestInstance G).Satisfies τ (e, (α, β)) then (1 : ℝ) else 0) =
      (1 + hadamardLeftSignTable τ (G.game.right e) α *
        hadamardRightSignTable τ (G.game.left e) β *
        hadamardRightSignTable τ (G.game.left e)
          (hadamardTestRightQuery e α β) *
        f2Sign (hadamardTestRhs e α)) / 2 := by
  by_cases h : β = hadamardTestRightQuery e α β
  · simp only [hadamardTestInstance, Max3Lin.Satisfies, hadamardTestVars, dite_eq_left h,
      Finset.sum_singleton, hadamardLeftSignTable, hadamardRightSignTable]
    rw [h.symm]
    rw [hadamardTestEqIndicatorSign]
    rw [f2Sign_add]
    have hsq :
        f2Sign (τ (.right (G.game.left e) β)) *
            f2Sign (τ (.right (G.game.left e) β)) = 1 :=
      f2Sign_sq _
    calc
      (1 + f2Sign (τ (.left (G.game.right e) α)) *
          f2Sign (hadamardTestRhs e α)) / 2 =
          (1 + f2Sign (τ (.left (G.game.right e) α)) *
            (f2Sign (τ (.right (G.game.left e) β)) *
              f2Sign (τ (.right (G.game.left e) β))) *
            f2Sign (hadamardTestRhs e α)) / 2 := by
              rw [hsq]
              ring
      _ = (1 + f2Sign (τ (.left (G.game.right e) α)) *
          f2Sign (τ (.right (G.game.left e) β)) *
          f2Sign (τ (.right (G.game.left e) β)) *
          f2Sign (hadamardTestRhs e α)) / 2 := by ring
  · simp only [hadamardTestInstance, Max3Lin.Satisfies, hadamardTestVars, dite_eq_right h]
    have hright_ne :
        (HadamardTestVariable.right (G.game.left e) β) ≠
          HadamardTestVariable.right (G.game.left e)
            (hadamardTestRightQuery e α β) := by
      intro h'
      apply h
      exact (HadamardTestVariable.right.inj h').2
    have hleft_mem :
        (HadamardTestVariable.left (G.game.right e) α) ∉
          ({HadamardTestVariable.right (G.game.left e) β,
            HadamardTestVariable.right (G.game.left e)
              (hadamardTestRightQuery e α β)} : Finset (HadamardTestVariable G)) := by
      simp
    have hright_mem :
        (HadamardTestVariable.right (G.game.left e) β) ∉
          ({HadamardTestVariable.right (G.game.left e)
              (hadamardTestRightQuery e α β)} : Finset (HadamardTestVariable G)) := by
      simp [hright_ne]
    have hsum :
        (∑ x ∈ ({HadamardTestVariable.left (G.game.right e) α,
          HadamardTestVariable.right (G.game.left e) β,
          HadamardTestVariable.right (G.game.left e)
            (hadamardTestRightQuery e α β)} : Finset (HadamardTestVariable G)), τ x) =
          τ (HadamardTestVariable.left (G.game.right e) α) +
            τ (HadamardTestVariable.right (G.game.left e) β) +
              τ (HadamardTestVariable.right (G.game.left e)
                (hadamardTestRightQuery e α β)) := by
      rw [Finset.sum_insert hleft_mem]
      rw [Finset.sum_insert hright_mem]
      simp [add_assoc]
    rw [hsum]
    rw [hadamardTestEqIndicatorSign]
    rw [f2Sign_add, f2Sign_add, f2Sign_add]
    simp only [hadamardLeftSignTable, hadamardRightSignTable]

open Classical in
lemma finiteProductAverageHalfAdd
    {E A B : Type*} [Fintype E] [Fintype A] [Fintype B]
    [Nonempty E] [Nonempty A] [Nonempty B]
    (P : E → A → B → ℝ) :
    (∑ e : E, ∑ a : A, ∑ b : B, (1 + P e a b) / 2) /
        (Fintype.card (E × (A × B)) : ℝ) =
      1 / 2 +
        ((∑ e : E,
          (∑ a : A, (∑ b : B, P e a b) / (Fintype.card B : ℝ)) /
            (Fintype.card A : ℝ)) /
          (Fintype.card E : ℝ)) / 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hpoint : ∀ e : E, ∀ a : A, ∀ b : B,
      (1 + P e a b) / 2 = (1 : ℝ) / 2 + P e a b / 2 := by
    intro e a b
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [div_eq_mul_inv]
  simp_rw [← Finset.sum_mul]
  field_simp

open Boolean
open Classical in
lemma hadamardTestSatFrac_eq_half_add_edgeCorrelationAverage
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    [Nonempty (Fin G.nE)]
    (τ : HadamardTestVariable G → F2) :
    (hadamardTestInstance G).satFrac τ =
      1 / 2 +
        edgeCorrelationAverage
          (fun e : Fin G.nE => G.game.right e)
          (fun e : Fin G.nE => G.game.left e)
          (fun e : Fin G.nE => linearProjectionMatrix (G.proj e))
          G.offset
          (hadamardLeftSignTable τ) (hadamardRightSignTable τ) / 2 := by
  have h := finiteProductAverageHalfAdd
    (E := Fin G.nE)
    (A := Fin G.kY → Bool)
    (B := Fin G.kX → Bool)
    (P := fun e α β =>
      hadamardLeftSignTable τ (G.game.right e) α *
        hadamardRightSignTable τ (G.game.left e) β *
        hadamardRightSignTable τ (G.game.left e)
          (PCP.BoolCube.mul β
            (matrixQueryApply (linearProjectionMatrix (G.proj e)) α)) *
        f2Sign (Codes.Hadamard.hadamard (G.offset e) (boolToF2Cube α)))
  rw [Max3Lin.satFrac_eq_sum]
  unfold edgeCorrelationAverage edgeCorrelation
  rw [Fintype.sum_prod_type
    (α₁ := Fin G.nE)
    (α₂ := (Fin G.kY → Bool) × (Fin G.kX → Bool))]
  simp_rw [Fintype.sum_prod_type
    (α₁ := Fin G.kY → Bool)
    (α₂ := Fin G.kX → Bool)]
  simp_rw [hadamardTestSatisfiesIndicator]
  simpa [HadamardTestQuery, hadamardTestRightQuery, hadamardTestRhs,
    Boolean.CubeFourier.expect, Fintype.card_prod, Nat.cast_mul] using h

/-- The Hadamard encoding of a source labeling: each table position is the inner product of the
vertex's label with the query. -/
def honestHadamardAssignment
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (L : G.Labeling) : HadamardTestVariable G → F2
  | .left y α => Codes.Hadamard.hadamard (L.2 y) (boolToF2Cube α)
  | .right x β => Codes.Hadamard.hadamard (L.1 x) (boolToF2Cube β)

open Boolean
open Classical in
lemma honestHadamard_satisfies_of_source_edge
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (L : G.Labeling) (e : Fin G.nE)
    (hL : G.game.SatisfiesEdge L e)
    (α : Fin G.kY → Bool) (β : Fin G.kX → Bool) :
    (hadamardTestInstance G).Satisfies
      (honestHadamardAssignment L) (e, (α, β)) := by
  let A := linearProjectionMatrix (G.proj e)
  have hproj := G.project_eq e (L.1 (G.game.left e))
  have hxy : L.2 (G.game.right e) =
      edgeMapApply A (L.1 (G.game.left e)) + G.offset e := by
    have hsome := hL
    change G.game.project e (L.1 (G.game.left e)) =
      some (L.2 (G.game.right e)) at hsome
    rw [hproj] at hsome
    have heq := Option.some.inj hsome
    rw [show A = linearProjectionMatrix (G.proj e) from rfl,
      linearProjectionMatrix_apply]
    exact heq.symm
  have hquery :
      boolToF2Cube (hadamardTestRightQuery e α β) =
        boolToF2Cube β + edgeDualQuery A (boolToF2Cube α) := by
    calc
      boolToF2Cube (hadamardTestRightQuery e α β) =
          boolToF2Cube β + boolToF2Cube (matrixQueryApply A α) := by
            exact boolToF2Cube_boolCubeMul _ _
      _ = boolToF2Cube β + edgeDualQuery A (boolToF2Cube α) := by
            rw [matrixQueryApply, boolToF2Cube_f2ToBoolCube]
  have hcomp := hadamardEdgeCompleteness A (G.offset e)
    (L.2 (G.game.right e)) (L.1 (G.game.left e))
    (boolToF2Cube α) (boolToF2Cube β) hxy
  change (∑ v ∈ hadamardTestVars e α β,
    honestHadamardAssignment L v) = hadamardTestRhs e α
  by_cases h : β = hadamardTestRightQuery e α β
  · have hcomp' := hcomp
    rw [← hquery, h.symm] at hcomp'
    rw [hadamardTestVars, dite_eq_left h]
    have hcancel := f2_add_self
      (Codes.Hadamard.hadamard (L.1 (G.game.left e)) (boolToF2Cube β))
    simpa [honestHadamardAssignment, hadamardTestRhs, hcancel, add_assoc] using hcomp'
  · have hright_ne :
        (HadamardTestVariable.right (G.game.left e) β) ≠
          HadamardTestVariable.right (G.game.left e)
            (hadamardTestRightQuery e α β) := by
      intro h'
      apply h
      exact (HadamardTestVariable.right.inj h').2
    have hleft_mem :
        (HadamardTestVariable.left (G.game.right e) α) ∉
          ({HadamardTestVariable.right (G.game.left e) β,
            HadamardTestVariable.right (G.game.left e)
              (hadamardTestRightQuery e α β)} : Finset (HadamardTestVariable G)) := by
      simp
    have hright_mem :
        (HadamardTestVariable.right (G.game.left e) β) ∉
          ({HadamardTestVariable.right (G.game.left e)
              (hadamardTestRightQuery e α β)} : Finset (HadamardTestVariable G)) := by
      simp [hright_ne]
    rw [hadamardTestVars, dite_eq_right h]
    rw [Finset.sum_insert hleft_mem, Finset.sum_insert hright_mem]
    have hcomp' := hcomp
    rw [← hquery] at hcomp'
    simpa [honestHadamardAssignment, hadamardTestRhs, add_assoc] using hcomp'

lemma hadamardTest_completeness_of_source_complete
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (hG : G.game.CompletelySatisfiable) :
    ∃ τ : HadamardTestVariable G → F2,
      ∀ q : HadamardTestQuery G,
        (hadamardTestInstance G).Satisfies τ q := by
  obtain ⟨L, hL⟩ := hG
  refine ⟨honestHadamardAssignment L, ?_⟩
  intro q
  exact honestHadamard_satisfies_of_source_edge L q.1 (hL q.1) q.2.1 q.2.2

/-- The honest Hadamard assignment preserves the source game's satisfied-edge fraction.

This is the imperfect-completeness step in the linear projection-game composition: every
satisfied source edge makes every query in its Hadamard fiber satisfy, while unsatisfied source
edges contribute a nonnegative number of satisfied queries. -/
theorem hadamardTest_satFrac_ge_source_satFrac
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (L : G.Labeling) :
    G.satFrac L ≤
      (hadamardTestInstance G).satFrac (honestHadamardAssignment L) := by
  classical
  let : Nonempty (Fin G.nE) :=
    ⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩⟩
  let Alpha := Fin G.kY → Bool
  let Beta := Fin G.kX → Bool
  have hE : (0 : ℝ) < (Fintype.card (Fin G.nE) : ℝ) := by
    simp only [Fintype.card_fin]
    exact_mod_cast (Fin.pos_iff_nonempty.mpr G.game.edge_nonempty)
  have hsource :
      G.satFrac L =
        (∑ e : Fin G.nE, if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) /
          (Fintype.card (Fin G.nE) : ℝ) := by
    unfold BundledLinearProjectionGame.satFrac
    unfold PCP.ProjectionLabelCoverMultigraph.satFrac
    rw [Finset.card_filter]
    push_cast
    rfl
  have hperedge (e : Fin G.nE) :
      (if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) *
          (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ) ≤
        ∑ α : Alpha, ∑ β : Beta,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0 := by
    by_cases he : G.game.SatisfiesEdge L e
    · have hpoint (α : Alpha) (β : Beta) :
          (if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0) = 1 := by
        exact ite_eq_left (honestHadamard_satisfies_of_source_edge L e he α β)
      simp only [he, ite_true, one_mul]
      calc
        (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ) =
            ∑ α : Alpha, ∑ β : Beta, (1 : ℝ) := by simp
        _ = ∑ α : Alpha, ∑ β : Beta,
            if (hadamardTestInstance G).Satisfies
                (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro α hα
              apply Finset.sum_congr rfl
              intro β hβ
              exact (hpoint α β).symm
        _ ≤ ∑ α : Alpha, ∑ β : Beta,
            if (hadamardTestInstance G).Satisfies
                (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0 := le_rfl
    · simp only [he, ite_false, zero_mul]
      positivity
  have hsum :
      (∑ e : Fin G.nE, if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) *
          (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ) ≤
        ∑ e : Fin G.nE, ∑ α : Alpha, ∑ β : Beta,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0 := by
    calc
      (∑ e : Fin G.nE, if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) *
            (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ) =
          ∑ e : Fin G.nE,
            ((if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) *
              (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ)) := by
                rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ ∑ e : Fin G.nE, ∑ α : Alpha, ∑ β : Beta,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun e he => hperedge e
  have hsumQ :
      (∑ e : Fin G.nE, if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) *
          (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ) ≤
        ∑ q : HadamardTestQuery G,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) q then (1 : ℝ) else 0 := by
    calc
      _ ≤ ∑ e : Fin G.nE, ∑ α : Alpha, ∑ β : Beta,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0 := hsum
      _ = ∑ e : Fin G.nE, ∑ ab : Alpha × Beta,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) (e, ab) then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro e he
            exact (Fintype.sum_prod_type'
              (f := fun α β =>
                if (hadamardTestInstance G).Satisfies
                    (honestHadamardAssignment L) (e, (α, β)) then (1 : ℝ) else 0)).symm
      _ = ∑ q : HadamardTestQuery G,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) q then (1 : ℝ) else 0 := by
            exact (Fintype.sum_prod_type'
              (f := fun e ab =>
                if (hadamardTestInstance G).Satisfies
                    (honestHadamardAssignment L) (e, ab) then (1 : ℝ) else 0)).symm
  have htest :
      (hadamardTestInstance G).satFrac (honestHadamardAssignment L) =
        (∑ q : HadamardTestQuery G,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) q then (1 : ℝ) else 0) /
          (Fintype.card (HadamardTestQuery G) : ℝ) := by
    exact Max3Lin.satFrac_eq_sum (hadamardTestInstance G) (honestHadamardAssignment L)
  rw [hsource, htest]
  have hcards :
      (Fintype.card (HadamardTestQuery G) : ℝ) =
        (Fintype.card (Fin G.nE) : ℝ) *
          (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ) := by
    simp [HadamardTestQuery, Alpha, Beta, Fintype.card_prod, Nat.cast_mul]
    ring
  rw [hcards]
  have hprod :
      (0 : ℝ) <
        (Fintype.card (Fin G.nE) : ℝ) *
          (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ) := by
    positivity
  apply (div_le_div_iff₀ hE hprod).2
  calc
    (∑ e : Fin G.nE, if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) *
          ((Fintype.card (Fin G.nE) : ℝ) *
            (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ)) =
        (Fintype.card (Fin G.nE) : ℝ) *
          ((∑ e : Fin G.nE, if G.game.SatisfiesEdge L e then (1 : ℝ) else 0) *
            (Fintype.card Alpha : ℝ) * (Fintype.card Beta : ℝ)) := by ring
    _ ≤ (Fintype.card (Fin G.nE) : ℝ) *
        (∑ q : HadamardTestQuery G,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) q then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left hsumQ hE.le
    _ = (∑ q : HadamardTestQuery G,
          if (hadamardTestInstance G).Satisfies
              (honestHadamardAssignment L) q then (1 : ℝ) else 0) *
        (Fintype.card (Fin G.nE) : ℝ) := by ring

lemma finsetIndicator_injective {n : ℕ} :
    Function.Injective (@finsetIndicator n) := by
  intro S T h
  apply Finset.ext
  intro i
  have hi := congrFun h i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [finsetIndicator, hS, hT] at hi ⊢

/-- Convert finite-set source labels to the `F₂` cube labels used by the source game. -/
def sourceLabelingOf {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (U : Fin G.nY → Finset (Fin G.kY))
    (V : Fin G.nX → Finset (Fin G.kX)) : G.Labeling :=
  (fun x => finsetIndicator (V x), fun y => finsetIndicator (U y))

lemma source_edge_iff {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (U : Fin G.nY → Finset (Fin G.kY))
    (V : Fin G.nX → Finset (Fin G.kX)) (e : Fin G.nE) :
    affineSatisfies
      (left := fun e => G.game.right e)
      (right := fun e => G.game.left e)
      (A := fun e => linearProjectionMatrix (G.proj e))
      (b := G.offset)
      U V e ↔
        G.game.SatisfiesEdge (sourceLabelingOf U V) e := by
  unfold affineSatisfies sourceLabelingOf
  constructor
  · intro hU
    have hproj := G.project_eq e (finsetIndicator (V (G.game.left e)))
    unfold PCP.ProjectionLabelCoverMultigraph.SatisfiesEdge
    rw [hproj]
    have hU' := congrArg finsetIndicator hU
    rw [finsetIndicator_boolSupport] at hU'
    simp only [matrixFrequencyAffineApply, boolToF2Cube_f2ToBoolCube] at hU'
    rw [linearProjectionMatrix_apply] at hU'
    simpa using congrArg (fun z => some z) hU'.symm
  · intro hs
    have hproj := G.project_eq e (finsetIndicator (V (G.game.left e)))
    apply finsetIndicator_injective
    have hsome := hs
    change G.game.project e (finsetIndicator (V (G.game.left e))) =
      some (finsetIndicator (U (G.game.right e))) at hsome
    rw [hproj] at hsome
    have heq := Option.some.inj hsome
    have hU' : finsetIndicator (U (G.game.right e)) =
        (G.proj e) (finsetIndicator (V (G.game.left e))) + G.offset e := heq.symm
    simp only [finsetIndicator_boolSupport, matrixFrequencyAffineApply,
      boolToF2Cube_f2ToBoolCube]
    rw [linearProjectionMatrix_apply]
    exact hU'

lemma source_satFrac_eq_affineSatFrac
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    (U : Fin G.nY → Finset (Fin G.kY))
    (V : Fin G.nX → Finset (Fin G.kX)) :
    G.game.satFrac (sourceLabelingOf U V) =
      affineSatFrac
        (left := fun e => G.game.right e)
        (right := fun e => G.game.left e)
        (A := fun e => linearProjectionMatrix (G.proj e))
        (b := G.offset)
        U V := by
  classical
  have hfilter :
      (Finset.univ : Finset (Fin G.nE)).filter
          (G.game.SatisfiesEdge (sourceLabelingOf U V)) =
        (Finset.univ : Finset (Fin G.nE)).filter
          (affineSatisfies
            (left := fun e => G.game.right e)
            (right := fun e => G.game.left e)
            (A := fun e => linearProjectionMatrix (G.proj e))
            (b := G.offset)
            U V) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (source_edge_iff U V e).symm
  unfold PCP.ProjectionLabelCoverMultigraph.satFrac affineSatFrac
  rw [hfilter]

lemma affineSatFrac_le_of_no
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    {sigma : ℝ} (hG : G.No sigma)
    (U : Fin G.nY → Finset (Fin G.kY))
    (V : Fin G.nX → Finset (Fin G.kX)) :
    affineSatFrac
        (left := fun e => G.game.right e)
        (right := fun e => G.game.left e)
        (A := fun e => linearProjectionMatrix (G.proj e))
        (b := G.offset)
        U V ≤ sigma := by
  rw [← source_satFrac_eq_affineSatFrac U V]
  exact hG (sourceLabelingOf U V)

lemma fourierSquareMarginal
    {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (p : X → S → ℝ) (hp : ∀ x, ∑ s : S, p x s = 1)
    (i : X) (s : S) :
    (∑ f : X → S, (∏ x, p x (f x)) *
      (if f i = s then (1 : ℝ) else 0)) =
      p i s := by
  classical
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  let t : X → Finset S := fun j => if j = i then {s} else Finset.univ
  have hfilter :
      (Finset.univ : Finset (X → S)).filter (fun f => f i = s) =
        Fintype.piFinset t := by
    ext f
    constructor
    · intro hf
      have hf' : f i = s := by simpa using hf
      apply Fintype.mem_piFinset.2
      intro a
      by_cases ha : a = i
      · subst a
        simp [t, hf']
      · simp [t, ha]
    · intro hf
      have hfi := Fintype.mem_piFinset.1 hf i
      simpa [t] using hfi
  rw [hfilter]
  rw [← Finset.prod_univ_sum t p]
  rw [Fintype.prod_eq_single i]
  · simp [t]
  · intro j hji
    simp [t, hji, hp j]

lemma fourierSquareWeightedCoordinate
    {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (p : X → S → ℝ) (hp : ∀ x, ∑ s : S, p x s = 1)
    (i : X) (q : S → ℝ) :
    (∑ f : X → S, (∏ x, p x (f x)) * q (f i)) =
      ∑ s : S, q s * p i s := by
  classical
  have hq : ∀ f : X → S, q (f i) =
      ∑ s : S, if f i = s then q s else 0 := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp
    · intro b hb hne
      have hne' : f i ≠ b := Ne.symm hne
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ (f i)) h
  calc
    (∑ f : X → S, (∏ x, p x (f x)) * q (f i)) =
        ∑ f : X → S, (∏ x, p x (f x)) *
          (∑ s : S, if f i = s then q s else 0) := by
            apply Finset.sum_congr rfl
            intro f hf
            rw [hq]
    _ = ∑ f : X → S, ∑ s : S,
          (∏ x, p x (f x)) * (if f i = s then q s else 0) := by
            apply Finset.sum_congr rfl
            intro f hf
            rw [Finset.mul_sum]
    _ = ∑ s : S, ∑ f : X → S,
          (∏ x, p x (f x)) * (if f i = s then q s else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ s : S, q s *
          (∑ f : X → S, (∏ x, p x (f x)) *
            (if f i = s then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro s hs
            calc
              (∑ f : X → S, (∏ x, p x (f x)) *
                  (if f i = s then q s else 0)) =
                ∑ f : X → S, q s *
                  ((∏ x, p x (f x)) *
                    (if f i = s then (1 : ℝ) else 0)) := by
                      apply Finset.sum_congr rfl
                      intro f hf
                      by_cases h : f i = s
                      · simp [h]
                        ring
                      · simp [h]
              _ = q s * (∑ f : X → S, (∏ x, p x (f x)) *
                    (if f i = s then (1 : ℝ) else 0)) := by
                      rw [Finset.mul_sum]
    _ = ∑ s : S, q s * p i s := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [fourierSquareMarginal p hp i s]

open Classical in
lemma affineFourierSquareMass_fixedEdge
    {X Y SX SY : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype SX] [DecidableEq SX]
    [Fintype SY] [DecidableEq SY]
    (pL : X → SX → ℝ) (pR : Y → SY → ℝ)
    (hpL : ∀ x, ∑ s : SX, pL x s = 1)
    (hpR : ∀ y, ∑ s : SY, pR y s = 1)
    (i : X) (j : Y) (T : SY → SX) :
    (∑ U : X → SX, ∑ V : Y → SY,
      (∏ x, pL x (U x)) * (∏ y, pR y (V y)) *
        (if U i = T (V j) then (1 : ℝ) else 0)) =
      ∑ s : SY, pR j s * pL i (T s) := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ V : Y → SY, ∑ U : X → SX,
        (∏ x, pL x (U x)) * (∏ y, pR y (V y)) *
          (if U i = T (V j) then (1 : ℝ) else 0)) =
      ∑ V : Y → SY, (∏ y, pR y (V y)) *
          (∑ U : X → SX, (∏ x, pL x (U x)) *
            (if U i = T (V j) then (1 : ℝ) else 0)) := by
              apply Finset.sum_congr rfl
              intro V hV
              calc
                (∑ U : X → SX,
                    (∏ x, pL x (U x)) * (∏ y, pR y (V y)) *
                      (if U i = T (V j) then (1 : ℝ) else 0)) =
                  ∑ U : X → SX, (∏ y, pR y (V y)) *
                    ((∏ x, pL x (U x)) *
                      (if U i = T (V j) then (1 : ℝ) else 0)) := by
                        apply Finset.sum_congr rfl
                        intro U hU
                        ring
                _ = (∏ y, pR y (V y)) *
                    (∑ U : X → SX, (∏ x, pL x (U x)) *
                      (if U i = T (V j) then (1 : ℝ) else 0)) := by
                        rw [Finset.mul_sum]
    _ = ∑ V : Y → SY, (∏ y, pR y (V y)) *
          pL i (T (V j)) := by
          apply Finset.sum_congr rfl
          intro V hV
          rw [fourierSquareMarginal pL hpL i (T (V j))]
    _ = ∑ s : SY, pR j s * pL i (T s) := by
          simpa [mul_comm] using
            (fourierSquareWeightedCoordinate pR hpR j
              (fun s => pL i (T s)))

open Boolean
open Classical in
theorem affineFourierSquareMass_le_value
    {X Y E : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] [Nonempty E]
    {l r : ℕ}
    (left : E → X) (right : E → Y)
    (A : E → Matrix (Fin l) (Fin r) F2)
    (b : E → (Fin l → F2))
    (L : X → (Fin l → Bool) → ℝ)
    (R : Y → (Fin r → Bool) → ℝ)
    (sigma : ℝ)
    (hLsq : ∀ x α, (L x α) ^ 2 = 1)
    (hRsq : ∀ y β, (R y β) ^ 2 = 1)
    (hvalue : ∀ U V, affineSatFrac left right A b U V ≤ sigma) :
    (∑ e : E, ∑ S : Finset (Fin r),
        (fourierCoeff (R (right e)) S) ^ 2 *
          (fourierCoeff (L (left e))
            (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) ^ 2) /
      (Fintype.card E : ℝ) ≤ sigma := by
  classical
  let pL : X → Finset (Fin l) → ℝ := fun x S =>
    (fourierCoeff (L x) S) ^ 2
  let pR : Y → Finset (Fin r) → ℝ := fun y S =>
    (fourierCoeff (R y) S) ^ 2
  have hpL : ∀ x, ∑ S : Finset (Fin l), pL x S = 1 := by
    intro x
    calc
      ∑ S : Finset (Fin l), pL x S =
          expect (fun α => (L x α) ^ 2) := by
            simpa [pL] using (parseval (L x))
      _ = expect (fun _ => (1 : ℝ)) := by
            congr 1
            funext α
            rw [hLsq]
      _ = 1 := expect_const 1
  have hpR : ∀ y, ∑ S : Finset (Fin r), pR y S = 1 := by
    intro y
    calc
      ∑ S : Finset (Fin r), pR y S =
          expect (fun β => (R y β) ^ 2) := by
            simpa [pR] using (parseval (R y))
      _ = expect (fun _ => (1 : ℝ)) := by
            congr 1
            funext β
            rw [hRsq]
      _ = 1 := expect_const 1
  have hLprod :
      ∑ U : X → Finset (Fin l), ∏ x, pL x (U x) = 1 := by
    calc
      (∑ U : X → Finset (Fin l), ∏ x, pL x (U x)) =
          ∏ x, ∑ S : Finset (Fin l), pL x S := by
            simpa using
              (Finset.sum_prod_piFinset
                (s := (Finset.univ : Finset (Finset (Fin l))))
                (fun x S => pL x S))
      _ = 1 := by
            simp_rw [hpL]
            simp
  have hRprod :
      ∑ V : Y → Finset (Fin r), ∏ y, pR y (V y) = 1 := by
    calc
      (∑ V : Y → Finset (Fin r), ∏ y, pR y (V y)) =
          ∏ y, ∑ S : Finset (Fin r), pR y S := by
            simpa using
              (Finset.sum_prod_piFinset
                (s := (Finset.univ : Finset (Finset (Fin r))))
                (fun y S => pR y S))
      _ = 1 := by
            simp_rw [hpR]
            simp
  let weight :
      (X → Finset (Fin l)) × (Y → Finset (Fin r)) → ℝ := fun p =>
    (∏ x, pL x (p.1 x)) * (∏ y, pR y (p.2 y))
  have hweight_sum :
      ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)), weight p = 1 := by
    calc
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)), weight p) =
          ∑ U : X → Finset (Fin l), ∑ V : Y → Finset (Fin r),
            (∏ x, pL x (U x)) * (∏ y, pR y (V y)) := by
              rw [Fintype.sum_prod_type]
      _ = (∑ U : X → Finset (Fin l), ∏ x, pL x (U x)) *
          (∑ V : Y → Finset (Fin r), ∏ y, pR y (V y)) := by
            rw [Fintype.sum_mul_sum]
      _ = 1 := by
            rw [hLprod, hRprod]
            norm_num
  have hweight_nonneg :
      ∀ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)), 0 ≤ weight p := by
    intro p
    dsimp [weight, pL, pR]
    positivity
  have hfrac (U : X → Finset (Fin l)) (V : Y → Finset (Fin r)) :
      affineSatFrac left right A b U V =
        (∑ e : E, if affineSatisfies left right A b U V e then
          (1 : ℝ) else 0) / (Fintype.card E : ℝ) := by
    unfold affineSatFrac
    rw [Finset.card_filter]
    push_cast
    rfl
  have hweighted_le :
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
        weight p * affineSatFrac left right A b p.1 p.2) ≤ sigma := by
    calc
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
          weight p * affineSatFrac left right A b p.1 p.2) ≤
          ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)), weight p * sigma := by
            apply Finset.sum_le_sum
            intro p hp
            exact mul_le_mul_of_nonneg_left
              (hvalue p.1 p.2) (hweight_nonneg p)
      _ = sigma := by
            rw [← Finset.sum_mul, hweight_sum]
            ring
  have hswap :
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
        weight p * ∑ e : E,
          (if affineSatisfies left right A b p.1 p.2 e then
            (1 : ℝ) else 0)) =
        ∑ e : E, ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
          weight p * (if affineSatisfies left right A b p.1 p.2 e then
            (1 : ℝ) else 0) := by
    calc
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
          weight p * ∑ e : E,
            (if affineSatisfies left right A b p.1 p.2 e then
              (1 : ℝ) else 0)) =
          ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
            ∑ e : E, weight p *
              (if affineSatisfies left right A b p.1 p.2 e then
                (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.mul_sum]
      _ = ∑ e : E, ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
            weight p * (if affineSatisfies left right A b p.1 p.2 e then
              (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
  have hfixed (e : E) :
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
        weight p * (if affineSatisfies left right A b p.1 p.2 e then
          (1 : ℝ) else 0)) =
        ∑ S : Finset (Fin r), pR (right e) S *
          pL (left e) (boolSupport (matrixFrequencyAffineApply (A e) (b e) S)) := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ U : X → Finset (Fin l), ∑ V : Y → Finset (Fin r),
          weight (U, V) *
            (if affineSatisfies left right A b U V e then
              (1 : ℝ) else 0)) =
          ∑ U : X → Finset (Fin l), ∑ V : Y → Finset (Fin r),
            ((∏ x, pL x (U x)) * (∏ y, pR y (V y))) *
              (if U (left e) =
                  boolSupport (matrixFrequencyAffineApply (A e) (b e) (V (right e))) then
                (1 : ℝ) else 0) := by
                apply Finset.sum_congr rfl
                intro U hU
                apply Finset.sum_congr rfl
                intro V hV
                by_cases h : U (left e) =
                      boolSupport (matrixFrequencyAffineApply (A e) (b e) (V (right e)))
                · simp [weight, affineSatisfies, h]
                · simp [weight, affineSatisfies, h]
      _ = ∑ S : Finset (Fin r), pR (right e) S *
          pL (left e) (boolSupport (matrixFrequencyAffineApply (A e) (b e) S)) := by
            exact affineFourierSquareMass_fixedEdge pL pR hpL hpR
              (left e) (right e)
              (fun S => boolSupport (matrixFrequencyAffineApply (A e) (b e) S))
  have hweighted_eq_mass :
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
        weight p * affineSatFrac left right A b p.1 p.2) =
        (∑ e : E, ∑ S : Finset (Fin r),
          pR (right e) S *
            pL (left e) (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) /
          (Fintype.card E : ℝ) := by
    calc
      (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
          weight p * affineSatFrac left right A b p.1 p.2) =
          ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
            weight p *
              ((∑ e : E, if affineSatisfies left right A b p.1 p.2 e then
                (1 : ℝ) else 0) / (Fintype.card E : ℝ)) := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [hfrac]
      _ = ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
            (weight p * ∑ e : E,
              (if affineSatisfies left right A b p.1 p.2 e then
                (1 : ℝ) else 0)) / (Fintype.card E : ℝ) := by
                apply Finset.sum_congr rfl
                intro p hp
                ring
      _ = (∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
            weight p * ∑ e : E,
              (if affineSatisfies left right A b p.1 p.2 e then
                (1 : ℝ) else 0)) / (Fintype.card E : ℝ) := by
                rw [Finset.sum_div]
      _ = (∑ e : E, ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
            weight p * (if affineSatisfies left right A b p.1 p.2 e then
              (1 : ℝ) else 0)) / (Fintype.card E : ℝ) := by
                rw [hswap]
        _ = (∑ e : E, ∑ S : Finset (Fin r),
            pR (right e) S *
              pL (left e) (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) /
            (Fintype.card E : ℝ) := by
                congr 1
                apply Finset.sum_congr rfl
                intro e he
                exact hfixed e
  calc
    (∑ e : E, ∑ S : Finset (Fin r),
        (fourierCoeff (R (right e)) S) ^ 2 *
          (fourierCoeff (L (left e))
            (boolSupport (matrixFrequencyAffineApply (A e) (b e) S))) ^ 2) /
        (Fintype.card E : ℝ) =
      ∑ p : (X → Finset (Fin l)) × (Y → Finset (Fin r)),
        weight p * affineSatFrac left right A b p.1 p.2 := by
          rw [hweighted_eq_mass]
    _ ≤ sigma := hweighted_le

open Boolean
open Classical in
theorem hadamardTest_soundness_of_source_no
    {G : BundledLinearProjectionGame f2FiniteFieldSpec}
    {sigma : ℝ} (hG : G.No sigma) (τ : HadamardTestVariable G → F2) :
    (hadamardTestInstance G).satFrac τ ≤ 1 / 2 + Real.sqrt sigma / 2 := by
  let : Nonempty (Fin G.nE) :=
    ⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩⟩
  have hcard : (0 : ℝ) < (Fintype.card (Fin G.nE) : ℝ) := by
    simp only [Fintype.card_fin]
    exact_mod_cast (Fin.pos_iff_nonempty.mpr G.game.edge_nonempty)
  have hsigma : 0 ≤ sigma := by
    let L : G.Labeling := (fun _ => 0, fun _ => 0)
    have hL : 0 ≤ G.satFrac L := by
      unfold BundledLinearProjectionGame.satFrac
      unfold PCP.ProjectionLabelCoverMultigraph.satFrac
      positivity
    linarith [hG L]
  have hLsq : ∀ x α, (hadamardLeftSignTable τ x α) ^ 2 = 1 := by
    intro x α
    have h := f2Sign_sq (τ (.left x α))
    simp only [hadamardLeftSignTable]
    simpa [pow_two] using h
  have hRsq : ∀ y β, (hadamardRightSignTable τ y β) ^ 2 = 1 := by
    intro y β
    have h := f2Sign_sq (τ (.right y β))
    simp only [hadamardRightSignTable]
    simpa [pow_two] using h
  have hmass :=
    affineFourierSquareMass_le_value
      (left := fun e : Fin G.nE => G.game.right e)
      (right := fun e : Fin G.nE => G.game.left e)
      (A := fun e => linearProjectionMatrix (G.proj e))
      (b := G.offset)
      (L := hadamardLeftSignTable τ)
      (R := hadamardRightSignTable τ)
      sigma hLsq hRsq
      (fun U V => affineSatFrac_le_of_no hG U V)
  let M : ℝ :=
    ∑ e : Fin G.nE, ∑ S : Finset (Fin G.kX),
      (fourierCoeff (hadamardRightSignTable τ (G.game.left e)) S *
        fourierCoeff (hadamardLeftSignTable τ (G.game.right e))
          (boolSupport (matrixFrequencyAffineApply
            (linearProjectionMatrix (G.proj e)) (G.offset e) S))) ^ 2
  have hMle : M / (Fintype.card (Fin G.nE) : ℝ) ≤ sigma := by
    calc
      M / (Fintype.card (Fin G.nE) : ℝ) =
          (∑ e : Fin G.nE, ∑ S : Finset (Fin G.kX),
            (fourierCoeff (hadamardRightSignTable τ (G.game.left e)) S) ^ 2 *
              (fourierCoeff (hadamardLeftSignTable τ (G.game.right e))
                (boolSupport (matrixFrequencyAffineApply
                  (linearProjectionMatrix (G.proj e)) (G.offset e) S))) ^ 2) /
            (Fintype.card (Fin G.nE) : ℝ) := by
              congr 1
              apply Finset.sum_congr rfl
              intro e he
              apply Finset.sum_congr rfl
              intro S hS
              ring
      _ ≤ sigma := hmass
  have hMle' : M ≤ sigma * (Fintype.card (Fin G.nE) : ℝ) := by
    exact (div_le_iff₀ hcard).mp hMle
  have hrootM :
      Real.sqrt M ≤ Real.sqrt sigma * Real.sqrt (Fintype.card (Fin G.nE) : ℝ) := by
    calc
      Real.sqrt M ≤ Real.sqrt (sigma * (Fintype.card (Fin G.nE) : ℝ)) :=
        Real.sqrt_le_sqrt hMle'
      _ = Real.sqrt sigma * Real.sqrt (Fintype.card (Fin G.nE) : ℝ) := by
        rw [Real.sqrt_mul hsigma]
  have hRparseval (y : Fin G.nX) :
      ∑ S : Finset (Fin G.kX),
        (fourierCoeff (hadamardRightSignTable τ y) S) ^ 2 = 1 := by
    calc
      ∑ S : Finset (Fin G.kX),
          (fourierCoeff (hadamardRightSignTable τ y) S) ^ 2 =
          expect (fun β => (hadamardRightSignTable τ y β) ^ 2) := by
            simpa using (parseval (hadamardRightSignTable τ y))
      _ = expect (fun _ => (1 : ℝ)) := by
            congr 1
            funext β
            exact hRsq y β
      _ = 1 := expect_const 1
  have hRmass :
      (∑ e : Fin G.nE, ∑ S : Finset (Fin G.kX),
        (fourierCoeff (hadamardRightSignTable τ (G.game.left e)) S) ^ 2) =
        (Fintype.card (Fin G.nE) : ℝ) := by
    calc
      (∑ e : Fin G.nE, ∑ S : Finset (Fin G.kX),
          (fourierCoeff (hadamardRightSignTable τ (G.game.left e)) S) ^ 2) =
          ∑ e : Fin G.nE, 1 := by
            apply Finset.sum_congr rfl
            intro e he
            exact hRparseval (G.game.left e)
      _ = (Fintype.card (Fin G.nE) : ℝ) := by simp
  have hquot :
      Real.sqrt M * Real.sqrt (Fintype.card (Fin G.nE) : ℝ) /
          (Fintype.card (Fin G.nE) : ℝ) ≤ Real.sqrt sigma := by
    apply (div_le_iff₀ hcard).2
    calc
      Real.sqrt M * Real.sqrt (Fintype.card (Fin G.nE) : ℝ) ≤
          (Real.sqrt sigma * Real.sqrt (Fintype.card (Fin G.nE) : ℝ)) *
            Real.sqrt (Fintype.card (Fin G.nE) : ℝ) :=
        mul_le_mul_of_nonneg_right hrootM (Real.sqrt_nonneg _)
      _ = Real.sqrt sigma *
            (Real.sqrt (Fintype.card (Fin G.nE) : ℝ) *
              Real.sqrt (Fintype.card (Fin G.nE) : ℝ)) := by ring
      _ = Real.sqrt sigma * (Fintype.card (Fin G.nE) : ℝ) := by
        rw [Real.mul_self_sqrt hcard.le]
  have hglobal :=
    edgeCorrelationAverage_le_globalCauchy
      (left := fun e : Fin G.nE => G.game.right e)
      (right := fun e : Fin G.nE => G.game.left e)
      (A := fun e => linearProjectionMatrix (G.proj e))
      (b := G.offset)
      (L := hadamardLeftSignTable τ)
      (R := hadamardRightSignTable τ)
  have hfirst :
      (∑ e : Fin G.nE, ∑ S : Finset (Fin G.kX),
        (fourierCoeff (hadamardRightSignTable τ (G.game.left e)) S *
          fourierCoeff (hadamardLeftSignTable τ (G.game.right e))
            (boolSupport (matrixFrequencyAffineApply
              (linearProjectionMatrix (G.proj e)) (G.offset e) S))) ^ 2) = M := by
    rfl
  rw [hfirst, hRmass] at hglobal
  have hcorr : edgeCorrelationAverage
      (fun e : Fin G.nE => G.game.right e)
      (fun e : Fin G.nE => G.game.left e)
      (fun e : Fin G.nE => linearProjectionMatrix (G.proj e))
      G.offset
      (hadamardLeftSignTable τ) (hadamardRightSignTable τ) ≤ Real.sqrt sigma := by
    exact hglobal.trans hquot
  rw [hadamardTestSatFrac_eq_half_add_edgeCorrelationAverage]
  linarith

end HadamardThreeLin

/-- A finite `3`-Lin instance over `F₂` with its two sizes bundled in.

`0 < m` is required so that the satisfied fraction is an average over a nonempty set, matching
`PCP.SlidingScale.CSP.testNonempty` and `SurveyLabelCover.edges_nonempty`. -/
structure BundledThreeLin where
  /-- number of variables (`n` in the column) -/
  n : ℕ
  /-- number of equations (`m` in the column) -/
  m : ℕ
  /-- there is at least one equation -/
  equations_pos : 0 < m
  /-- the instance itself -/
  inst : Max3Lin (Fin n) (Fin m)

namespace BundledThreeLin

/-- The instance size: variables plus equations. -/
def size (I : BundledThreeLin) : ℕ := I.n + I.m

/-- There is at least one equation. -/
instance nonemptyEquations (I : BundledThreeLin) : Nonempty (Fin I.m) :=
  ⟨⟨0, I.equations_pos⟩⟩

/-- The fraction of equations an assignment satisfies. -/
def satFrac (I : BundledThreeLin) (x : Max3Lin.Space (Fin I.n)) : ℝ :=
  I.inst.satFrac x

/-- The YES side of a gap: some assignment satisfies at least a `t` fraction. -/
def Yes (I : BundledThreeLin) (t : ℝ) : Prop :=
  ∃ x : Max3Lin.Space (Fin I.n), t ≤ I.satFrac x

/-- The NO side of a gap: no assignment satisfies more than a `t` fraction. -/
def No (I : BundledThreeLin) (t : ℝ) : Prop :=
  ∀ x : Max3Lin.Space (Fin I.n), I.satFrac x ≤ t

/-- **Every instance has an assignment satisfying at least half the equations.** -/
theorem yes_half (I : BundledThreeLin) : I.Yes (1 / 2) :=
  Max3Lin.exists_half_le_satFrac I.inst

/-- A NO threshold below `1/2` is unsatisfiable: this is the precise sense in which `1/2` is
the baseline of §5, item 2. -/
theorem half_le_of_no {I : BundledThreeLin} {t : ℝ} (h : I.No t) : 1 / 2 ≤ t := by
  obtain ⟨x, hx⟩ := I.yes_half
  exact le_trans hx (h x)

end BundledThreeLin

namespace BundledThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [Fintype E] [Nonempty E]

/-- Present a finite-carrier `Max3Lin` instance in the bundled `Fin`-indexed target format. -/
def ofMax3Lin (I : Max3Lin ι E) : BundledThreeLin where
  n := Fintype.card ι
  m := Fintype.card E
  equations_pos := Fintype.card_pos
  inst := I.toFin

theorem hadamardTest_size
    {G : BundledLinearProjectionGame HadamardThreeLin.f2FiniteFieldSpec}
    [Nonempty (Fin G.nE)] :
    (ofMax3Lin (HadamardThreeLin.hadamardTestInstance G)).size =
      (G.nY * 2 ^ G.kY + G.nX * 2 ^ G.kX) +
        G.nE * 2 ^ G.kY * 2 ^ G.kX := by
  simp [ofMax3Lin, size, HadamardThreeLin.hadamardTestVariable_card]
  ring_nf

theorem hadamardTest_size_le
    {G : BundledLinearProjectionGame HadamardThreeLin.f2FiniteFieldSpec}
    [Nonempty (Fin G.nE)] {s A : ℕ}
    (hsize : G.size ≤ s) (hA : 1 ≤ A)
    (hX : G.leftAlphabetSize ≤ A) (hY : G.rightAlphabetSize ≤ A) :
    (ofMax3Lin (HadamardThreeLin.hadamardTestInstance G)).size ≤ s * A ^ 2 := by
  have hpowX : 2 ^ G.kX ≤ A := by
    simpa [BundledLinearProjectionGame.leftAlphabetSize] using hX
  have hpowY : 2 ^ G.kY ≤ A := by
    simpa [BundledLinearProjectionGame.rightAlphabetSize] using hY
  rw [hadamardTest_size]
  have hnX : G.nX * 2 ^ G.kX ≤ G.nX * A :=
    Nat.mul_le_mul_left _ hpowX
  have hnY : G.nY * 2 ^ G.kY ≤ G.nY * A :=
    Nat.mul_le_mul_left _ hpowY
  have hnE : G.nE * 2 ^ G.kY * 2 ^ G.kX ≤ G.nE * A * A := by
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hpowY) hpowX
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hsum :
      G.nY * 2 ^ G.kY + G.nX * 2 ^ G.kX +
          G.nE * 2 ^ G.kY * 2 ^ G.kX ≤
        (G.nY + G.nX + G.nE) * A ^ 2 := by
    calc
      G.nY * 2 ^ G.kY + G.nX * 2 ^ G.kX +
            G.nE * 2 ^ G.kY * 2 ^ G.kX ≤
          G.nY * A + G.nX * A + G.nE * A * A := by omega
      _ ≤ G.nY * A ^ 2 + G.nX * A ^ 2 + G.nE * A ^ 2 := by
        apply Nat.add_le_add
        · exact Nat.add_le_add
            (Nat.mul_le_mul_left G.nY hA2) (Nat.mul_le_mul_left G.nX hA2)
        · simp [pow_two, Nat.mul_assoc]
      _ = (G.nY + G.nX + G.nE) * A ^ 2 := by ring
  have hsize' : G.nY + G.nX + G.nE ≤ s := by
    simpa [BundledLinearProjectionGame.size, add_assoc, add_left_comm, add_comm] using hsize
  exact hsum.trans (Nat.mul_le_mul_right _ hsize')

theorem satFrac_ofMax3Lin (I : Max3Lin ι E) (x : ι → F2) :
    (ofMax3Lin I).satFrac (Max3Lin.toFinAssignment x) = I.satFrac x := by
  change I.toFin.satFrac (Max3Lin.toFinAssignment x) = I.satFrac x
  exact I.satFrac_toFin x

theorem no_ofMax3Lin {I : Max3Lin ι E} {t : ℝ}
    (h : ∀ x : ι → F2, I.satFrac x ≤ t) :
    (ofMax3Lin I).No t := by
  intro y
  exact (I.satFrac_toFin_fromFinAssignment y).trans_le (h _)

theorem yes_ofMax3Lin {I : Max3Lin ι E} {t : ℝ}
    (h : ∃ x : ι → F2, t ≤ I.satFrac x) :
    (ofMax3Lin I).Yes t := by
  obtain ⟨x, hx⟩ := h
  exact ⟨Max3Lin.toFinAssignment x, hx.trans_eq (I.satFrac_toFin x).symm⟩

end BundledThreeLin

/-- **YES side of the `1/2 + 1/poly n` gap problem**: some assignment satisfies at least a
`1/2 + γ(size)` fraction of the equations, with `γ` inverse-polynomial in the instance size
(`PCP.SlidingScale.PolyLowerBoundInN`). -/
def Gap3LinNearHalfYes (γ : ℕ → ℝ) (I : BundledThreeLin) : Prop :=
  I.Yes (1 / 2 + γ I.size)

/-- **NO side of the `1/2 + 1/poly n` gap problem**: no assignment satisfies more than a
`1/2 + γ'(size)` fraction of the equations. -/
def Gap3LinNearHalfNo (γ' : ℕ → ℝ) (I : BundledThreeLin) : Prop :=
  I.No (1 / 2 + γ' I.size)

/-- **The NO threshold cannot dip below `1/2`.**  A consequence of the random-assignment
baseline, and the reason the gap problem is stated at `1/2 + γ` rather than at `γ`; compare
the same remark at `UniqueGames.DKKMS.MainResultStatement`. -/
theorem nonneg_of_gap3LinNearHalfNo {γ' : ℕ → ℝ} {I : BundledThreeLin}
    (h : Gap3LinNearHalfNo γ' I) : 0 ≤ γ' I.size := by
  have h2 : 1 / 2 ≤ 1 / 2 + γ' I.size := BundledThreeLin.half_le_of_no h
  linarith

/--
**Hardness of satisfying a `1/2 + 1/poly n` fraction of the equations** (§5, item 2).

There are `γ` bounded below by an inverse polynomial (`PolyLowerBoundInN`) and `γ'` with
`0 ≤ γ' < γ` such that, for all sufficiently large input sizes `n`, the source promise problem
`P` reduces to the 3Lin gap problem `(1/2 + γ, 1/2 + γ')` (thresholds evaluated at the output
size) with output size polynomial in `n`.  As throughout this component, the polynomial-time
clause of "NP-hard" is not expressible here and is replaced by a `SizedGapReduction` from an
abstract source problem (see `PCP.SlidingScale.Basic`).
-/
def Gap3LinNearHalfHardness (P : SizedPromiseProblem) : Prop :=
  ∃ γ γ' : ℕ → ℝ, PolyLowerBoundInN γ ∧ (∀ k : ℕ, 0 ≤ γ' k) ∧ (∀ k : ℕ, γ' k < γ k) ∧
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∃ bound : ℕ → ℕ, PolyInN (fun n => (bound n : ℝ)) ∧
      ∀ n : ℕ, n₀ ≤ n →
        Nonempty (SizedGapReduction (fun _ : P.Inst n => n) BundledThreeLin.size
          (fun x : P.Inst n => P.Yes x) (fun x : P.Inst n => P.No x)
          (Gap3LinNearHalfYes γ) (Gap3LinNearHalfNo γ') bound)

/--
**The implication of §5, item 2**: the Linear Projection Games Conjecture (Conjecture 2.4)
implies hardness of satisfying a `1/2 + 1/poly n` fraction of a 3Lin instance.
-/
theorem gap3Lin_nearHalf_hardness_of_linearProjectionGames {P : SizedPromiseProblem}
    (h : LinearProjectionGamesConjecture P) : Gap3LinNearHalfHardness P := by
  obtain ⟨eps0, delta0, heps0, heps0lt, hdelta0, hdelta0lt, hconj⟩ := h
  obtain ⟨Cs, ps, hCs, hps, hsize0⟩ := heps0.le_of_two_le
  obtain ⟨Ct, pt, hCt, hpt, hsize1⟩ := hdelta0.le_of_two_le
  let c : ℝ := 1 / 16
  have hsqrtc : Real.sqrt c = (1 / 4 : ℝ) := by
    have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
      have hnonneg : 0 ≤ Real.sqrt (16 : ℝ) := Real.sqrt_nonneg _
      have hsq : (Real.sqrt (16 : ℝ)) ^ 2 = 16 := by
        rw [Real.sq_sqrt]
        norm_num
      nlinarith
    dsimp [c]
    rw [div_eq_mul_inv, Real.sqrt_mul (by positivity)]
    simp [hsqrt]
  have htail : ∀ C p : ℝ, 0 < p →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C / (n : ℝ) ^ p < c := by
    intro C p hp
    have hpow : Tendsto (fun x : ℝ => x ^ (-p)) atTop (nhds (0 : ℝ)) :=
      tendsto_rpow_neg_atTop hp
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-p)) atTop (nhds (0 : ℝ)) :=
      hpow.comp hnat
    have hmul : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-p)) atTop (nhds (0 : ℝ)) := by
      simpa using hneg.const_mul C
    have hev : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-p) < c := by
      exact hmul.eventually (Iio_mem_nhds (by norm_num [c]))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨max N 1, ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hrewrite : C / (n : ℝ) ^ p = C * (n : ℝ) ^ (-p) := by
      rw [Real.rpow_neg hnpos.le]
      field_simp
    rw [hrewrite]
    exact hN n hnN
  obtain ⟨Ne, hNe⟩ := htail Cs ps hps
  obtain ⟨Nd, hNd⟩ := htail Ct pt hpt
  let eps : ℕ → ℝ := fun n => max c (eps0 n)
  let delta : ℕ → ℝ := fun n => max c (delta0 n)
  have heps_pos : ∀ n : ℕ, 2 ≤ n → 0 < eps n := by
    intro n hn
    exact lt_of_lt_of_le (by norm_num [c]) (le_max_left _ _)
  have heps_lt : ∀ n : ℕ, 2 ≤ n → eps n < 1 := by
    intro n hn
    simp only [eps]
    exact max_lt (by norm_num [c]) (heps0lt n hn)
  have heps_ge : ∀ n : ℕ, 2 ≤ n → eps0 n ≤ eps n := by
    intro n hn
    exact le_max_right _ _
  have hdelta_pos : ∀ n : ℕ, 2 ≤ n → 0 < delta n := by
    intro n hn
    exact lt_of_lt_of_le (by norm_num [c]) (le_max_left _ _)
  have hdelta_lt : ∀ n : ℕ, 2 ≤ n → delta n < 1 := by
    intro n hn
    simp only [delta]
    exact max_lt (by norm_num [c]) (hdelta0lt n hn)
  have hdelta_ge : ∀ n : ℕ, 2 ≤ n → delta0 n ≤ delta n := by
    intro n hn
    exact le_max_right _ _
  obtain ⟨R, hAlphabet, hSize⟩ :=
    hconj eps delta heps_pos heps_lt heps_ge hdelta_pos hdelta_lt hdelta_ge
  obtain ⟨B, hB⟩ := hAlphabet
  obtain ⟨C, p, hC, hp, hSizeBound⟩ := hSize
  let A : ℕ := max 1 (Nat.ceil (B c c))
  let n₀ : ℕ := max 2 (max Ne Nd)
  have hn₀ : 2 ≤ n₀ := le_max_left _ _
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : (0 : ℝ) < (A : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hAreal : B c c ≤ (A : ℝ) := by
    have hceil : B c c ≤ (Nat.ceil (B c c) : ℝ) := Nat.le_ceil _
    have hmax : (Nat.ceil (B c c) : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast (le_max_right 1 (Nat.ceil (B c c)))
    exact hceil.trans hmax
  have hbound_poly :
      PolyInN (fun n => ((R.sizeBound n * A ^ 2 : ℕ) : ℝ)) := by
    refine ⟨C * (A : ℝ) ^ 2, p, ?_, hp, ?_⟩
    · positivity
    · intro n hn
      have hs := hSizeBound n hn
      change (R.sizeBound n : ℝ) ≤ C * (n : ℝ) ^ p at hs
      change ((R.sizeBound n * A ^ 2 : ℕ) : ℝ) ≤
        (C * (A : ℝ) ^ 2) * (n : ℝ) ^ p
      rw [Nat.cast_mul, Nat.cast_pow]
      calc
        (R.sizeBound n : ℝ) * (A : ℝ) ^ 2 ≤
            (C * (n : ℝ) ^ p) * (A : ℝ) ^ 2 := by
              gcongr
        _ = (C * (A : ℝ) ^ 2) * (n : ℝ) ^ p := by ring
  refine ⟨fun _ => (1 / 4 : ℝ), fun _ => (1 / 8 : ℝ), ?_, ?_, ?_, ?_⟩
  · refine ⟨4, 0, by norm_num, by norm_num, ?_⟩
    intro n hn
    simp
  · intro k
    norm_num
  · intro k
    norm_num
  refine ⟨n₀, hn₀, fun n => R.sizeBound n * A ^ 2, hbound_poly, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans hn₀ hn
  have hnNe : Ne ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnNd : Nd ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have heps_small : eps n = c := by
    have heps0_small : eps0 n < c := by
      exact lt_of_le_of_lt (hsize0 n hn2) (hNe n hnNe)
    simp only [eps]
    exact max_eq_left (le_of_lt heps0_small)
  have hdelta_small : delta n = c := by
    have hdelta0_small : delta0 n < c := by
      exact lt_of_le_of_lt (hsize1 n hn2) (hNd n hnNd)
    simp only [delta]
    exact max_eq_left (le_of_lt hdelta0_small)
  let f : P.Inst n → BundledThreeLin := fun x =>
    let G := R.reduce x
    let : Nonempty (HadamardThreeLin.HadamardTestQuery G) :=
      ⟨⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩,
        (fun _ => false, fun _ => false)⟩⟩
    BundledThreeLin.ofMax3Lin (HadamardThreeLin.hadamardTestInstance G)
  refine ⟨{ reduce := f, size_le := ?_, completeness := ?_, soundness := ?_ }⟩
  · intro x
    let G := R.reduce x
    let : Nonempty (Fin G.nE) :=
      ⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩⟩
    let : Nonempty (HadamardThreeLin.HadamardTestQuery G) :=
      ⟨⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩,
        (fun _ => false, fun _ => false)⟩⟩
    have hleft : G.leftAlphabetSize ≤ A := by
      have hleftReal : (G.leftAlphabetSize : ℝ) ≤ (R.alphabetBound n : ℝ) := by
        exact_mod_cast R.leftAlphabet_le n x
      have hBReal : (R.alphabetBound n : ℝ) ≤ B c c := by
        simpa [heps_small, hdelta_small] using hB n hn2
      exact_mod_cast (hleftReal.trans (hBReal.trans hAreal))
    have hright : G.rightAlphabetSize ≤ A := by
      have hrightReal : (G.rightAlphabetSize : ℝ) ≤ (R.alphabetBound n : ℝ) := by
        exact_mod_cast R.rightAlphabet_le n x
      have hBReal : (R.alphabetBound n : ℝ) ≤ B c c := by
        simpa [heps_small, hdelta_small] using hB n hn2
      exact_mod_cast (hrightReal.trans (hBReal.trans hAreal))
    simpa [f, G] using
      (BundledThreeLin.hadamardTest_size_le (G := G) (R.size_le n x) hA hleft hright)
  · intro x hx
    let G := R.reduce x
    let : Nonempty (Fin G.nE) :=
      ⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩⟩
    let : Nonempty (HadamardThreeLin.HadamardTestQuery G) :=
      ⟨⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩,
        (fun _ => false, fun _ => false)⟩⟩
    let J := HadamardThreeLin.hadamardTestInstance G
    obtain ⟨L, hL⟩ := R.completeness n x hx
    have hhonest :=
      HadamardThreeLin.hadamardTest_satFrac_ge_source_satFrac (G := G) L
    have hJ : 1 / 2 + (1 / 4 : ℝ) ≤
        J.satFrac (HadamardThreeLin.honestHadamardAssignment L) := by
      calc
        1 / 2 + (1 / 4 : ℝ) ≤ 1 - delta n := by
          rw [hdelta_small]
          norm_num
        _ ≤ G.satFrac L := hL
        _ ≤ J.satFrac (HadamardThreeLin.honestHadamardAssignment L) := by
          simpa [J] using hhonest
    have hyes : (BundledThreeLin.ofMax3Lin J).Yes (1 / 2 + (1 / 4 : ℝ)) :=
      BundledThreeLin.yes_ofMax3Lin (I := J)
        ⟨HadamardThreeLin.honestHadamardAssignment L, hJ⟩
    simpa [Gap3LinNearHalfYes, f, G, J] using hyes
  · intro x hx
    let G := R.reduce x
    let : Nonempty (Fin G.nE) :=
      ⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩⟩
    let : Nonempty (HadamardThreeLin.HadamardTestQuery G) :=
      ⟨⟨⟨0, Fin.pos_iff_nonempty.mpr G.game.edge_nonempty⟩,
        (fun _ => false, fun _ => false)⟩⟩
    let J := HadamardThreeLin.hadamardTestInstance G
    have hno : (BundledThreeLin.ofMax3Lin J).No (1 / 2 + (1 / 8 : ℝ)) := by
      apply BundledThreeLin.no_ofMax3Lin (I := J)
      intro τ
      have hs := HadamardThreeLin.hadamardTest_soundness_of_source_no
        (G := G) (R.soundness n x hx) τ
      rw [heps_small] at hs
      rw [hsqrtc] at hs
      norm_num [div_eq_mul_inv] at hs ⊢
      simpa [J] using hs
    simpa [Gap3LinNearHalfNo, f, G, J] using hno

/-! ## Why the linear conjecture must have completeness error (§2)

> Since there is an efficient algorithm that solves a fully satisfiable system of linear
> equations, in this case there must be completeness error too.

Polynomial time is not expressible in this library, so what is recorded below is the
mathematical content the efficient algorithm rests on: a 3Lin instance over `F₂` *is* an
affine system `A x = b` for an explicit `F₂`-linear map `A`, and full satisfiability is
membership of `b` in the range of `A` — a question of linear algebra, settled by Gaussian
elimination.  This is why the YES side of `PCP.SlidingScale.LinearProjectionGamesConjecture` is
`1 - δ` and not `1`, and, downstream, why the 3Lin gap above sits at `1/2 + γ` on both sides.
-/

section LinearSystem

open Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [Fintype E]

/-- **A 3Lin instance as an `F₂`-linear map.**  The `e`-th coordinate of `A x` is the sum of
`x` over the three variables of the equation `e`, so the instance is the affine system
`A x = rhs`. -/
def threeLinSystem (inst : UniqueGames.DKKMS.ThreeLin ι E) :
    UniqueGames.DKKMS.ThreeLin.Space ι →ₗ[F2] (E → F2) where
  toFun x := fun e => ∑ i ∈ inst.vars e, x i
  map_add' x y := by
    funext e
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    funext e
    simp [Finset.mul_sum]

omit [Fintype ι] [Fintype E] in
@[simp] theorem threeLinSystem_apply (inst : UniqueGames.DKKMS.ThreeLin ι E)
    (x : UniqueGames.DKKMS.ThreeLin.Space ι) (e : E) :
    threeLinSystem inst x e = ∑ i ∈ inst.vars e, x i := rfl

omit [Fintype E] in
/-- Satisfying an equation is satisfying the corresponding row of the linear system. -/
theorem satisfies_iff_threeLinSystem (inst : UniqueGames.DKKMS.ThreeLin ι E)
    (x : UniqueGames.DKKMS.ThreeLin.Space ι) (e : E) :
    inst.Satisfies x e ↔ threeLinSystem inst x e = inst.rhs e := by
  rw [UniqueGames.DKKMS.ThreeLin.satisfies_iff, threeLinSystem_apply]

omit [Fintype E] in
/-- **Full satisfiability is a linear-algebra question**: a 3Lin instance is fully
satisfiable exactly when its right-hand side lies in the range of `threeLinSystem`, and the
satisfying assignments are exactly the preimages.  Gaussian elimination decides this and
produces a witness; only its *running time* is not expressed here. -/
theorem exists_satisfying_iff_rhs_mem_range (inst : UniqueGames.DKKMS.ThreeLin ι E) :
    (∃ x : UniqueGames.DKKMS.ThreeLin.Space ι, ∀ e : E, inst.Satisfies x e)
      ↔ inst.rhs ∈ LinearMap.range (threeLinSystem inst) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, funext fun e => (satisfies_iff_threeLinSystem inst x e).1 (hx e)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun e => (satisfies_iff_threeLinSystem inst x e).2 (congrFun hx e)⟩

/-- Full satisfiability is decidable.  Note what this instance is and is not: it is brute
force over all assignments, which is *not* the efficient algorithm the column invokes.  The
efficient algorithm is Gaussian elimination on `threeLinSystem`, and the sense in which it
applies is `exists_satisfying_iff_rhs_mem_range`; its polynomial running time is not
expressible here. -/
instance decidableFullySatisfiable (inst : UniqueGames.DKKMS.ThreeLin ι E) :
    Decidable (∃ x : UniqueGames.DKKMS.ThreeLin.Space ι, ∀ e : E, inst.Satisfies x e) := by
  have : DecidablePred fun x : UniqueGames.DKKMS.ThreeLin.Space ι => ∀ e : E, inst.Satisfies x e :=
    fun x => decidable_of_iff (∀ e : E, threeLinSystem inst x e = inst.rhs e)
      (by simp only [← satisfies_iff_threeLinSystem])
  exact Fintype.decidableExistsFintype

open Classical in
/-- Value `1` means every equation is satisfied. -/
theorem satFrac_eq_one_iff [Nonempty E] (inst : UniqueGames.DKKMS.ThreeLin ι E)
    (x : UniqueGames.DKKMS.ThreeLin.Space ι) :
    inst.satFrac x = 1 ↔ ∀ e : E, inst.Satisfies x e := by
  have hE : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
  rw [UniqueGames.DKKMS.ThreeLin.satFrac, div_eq_one_iff_eq (ne_of_gt hE)]
  constructor
  · intro hcard
    have hcard' : (Finset.univ.filter fun e => inst.Satisfies x e).card = Fintype.card E := by
      exact_mod_cast hcard
    have huniv : (Finset.univ.filter fun e => inst.Satisfies x e) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard')
    intro e
    have he : e ∈ (Finset.univ.filter fun e => inst.Satisfies x e) := by
      rw [huniv]; exact Finset.mem_univ e
    exact (Finset.mem_filter.1 he).2
  · intro hall
    have huniv : (Finset.univ.filter fun e => inst.Satisfies x e) = Finset.univ :=
      Finset.filter_true_of_mem fun e _ => hall e
    rw [huniv]
    simp

/-- **A 3Lin instance of value `1` hands one a solution of a linear system.**  This is the
statement §2 of the column appeals to when it says that the linear conjecture must have
completeness error. -/
theorem exists_satisfying_of_satFrac_eq_one [Nonempty E] (inst : UniqueGames.DKKMS.ThreeLin ι E)
    {x : UniqueGames.DKKMS.ThreeLin.Space ι} (h : inst.satFrac x = 1) :
    inst.rhs ∈ LinearMap.range (threeLinSystem inst) :=
  (exists_satisfying_iff_rhs_mem_range inst).1 ⟨x, (satFrac_eq_one_iff inst x).1 h⟩

end LinearSystem

end

end PCP.SlidingScale
