import PCP.Dinur.AssignmentTester
import Boolean.FKN.CubeFourier
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The Long-Code (dictatorship) objects and test of Dinur §7 / Theorem 7.1

This file builds the objects of the explicit inner assignment tester of Dinur,
*The PCP theorem by gap amplification*, §7 (Theorem 5.1 / Lemma 7.2), on top of
the list-decoding reduction of `PCP.Dinur.AssignmentTester`.

## The long code

Where a Hadamard-code tester checks linearity (`f(a·x) = a·f(x)`, the Blum–Luby–Rubinfeld
test), Dinur §7 uses the long code (dictatorship code):

* `L = {f : {0,1}^s → {0,1}}` is the set of all Boolean functions on `s` bits
  (`LongCodeInput s`);
* for `a ∈ {0,1}^s`, the dictator codeword `A_a : L → {0,1}` is `A_a(f) = f(a)`
  (Eq. 12, here `Acode a`);
* a proof word is an arbitrary `A : L → {0,1}` (`LongCodeWord s`);
* `A_a, A_{a'}` for `a ≠ a'` are `½`-far (`Acode_half_far`).

The test reads a folded word `A`, tosses coins, and applies a 3-bit predicate to
three queried values `A f₁, A f₂, A f₃` (Theorem 7.1).

## Folding

A word `A` is

* **folded over true** iff `A (¬f) = ¬ A f` for all `f` (`FoldedTrue`), and
* **folded over `ψ`** iff `A f = A (f ∧ ψ)` for all `f` (`FoldedPsi`),

where `f ∧ ψ` is the pointwise AND.  Folding lets `A` be specified on a quotient
`L'_ψ ⊂ L` and (in the Fourier proof of Appendix B) kills all even-degree and
`ψ`-incompatible Fourier coefficients, which is what the dictatorship soundness uses.

## Contents

* the long-code objects (`Acode`, `FoldedTrue`/`FoldedPsi`, the abstract test
  `LongCodeTest`, the modified test `T′` through `modifiedRejectProb`);
* `Acode` is folded over true and over any `ψ` it satisfies
  (`Acode_foldedTrue`, `Acode_foldedPsi`);
* distinct dictators are `½`-far (`Acode_half_far`), the code distance underlying
  list-decoding;
* folding over true makes the mean vanish (`sum_signOf_eq_zero_of_foldedTrue`);
* the predicates `LongCodeTestComplete` (Theorem 7.1 (i)) and
  `LongCodeTestStrongSoundness` (Theorem 7.1 (ii), proved in Appendix B from Prop B.3,
  the Friedgut–Kalai–Naor Theorem B.4 and Prop B.2): a folded `A` that is `δ`-far from
  every satisfying dictator is rejected with probability `≥ c·δ`.  Here soundness is a
  hypothesis;
* the two elementary cases of Proposition 7.3 for `T′` (`modifiedReject_lb_of_far`,
  `modifiedReject_lb_of_parity`).

The concrete Appendix-B test satisfies the soundness predicate in
`PCP.Dinur.LongCode.AppendixB`, assuming `FKN_FirstTwoLevels`; `PCP.Dinur.LongCode.FKN`
proves that statement; and `PCP.Dinur.LongCode.AssignmentTesterConcrete` assembles the
resulting §7 assignment tester.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

/-! ### The long-code objects (Dinur §7, Eq. 12) -/

/-- A long-code *input* `f ∈ L`: an arbitrary Boolean function on `s` bits. -/
abbrev LongCodeInput (s : ℕ) := (Fin s → Bool) → Bool

/-- A long-code *word* `A : L → {0,1}`: the proof oracle the test queries. -/
abbrev LongCodeWord (s : ℕ) := LongCodeInput s → Bool

/-- The **dictator codeword** `A_a(f) = f(a)` (Dinur Eq. 12).  The set
`{Acode a | a ∈ {0,1}^s}` is the Long-Code. -/
def Acode {s : ℕ} (a : Fin s → Bool) : LongCodeWord s := fun f => f a

@[simp] theorem Acode_apply {s : ℕ} (a : Fin s → Bool) (f : LongCodeInput s) :
    Acode a f = f a := rfl

/-! ### Folding (Dinur §7: "folded over true" and "folded over `ψ`") -/

/-- Pointwise negation of a long-code input (the `−f` of §7). -/
def negInput {s : ℕ} (f : LongCodeInput s) : LongCodeInput s := fun x => ! f x

/-- Pointwise AND of an input with the predicate `ψ` (the `f ∧ ψ` of §7).  Here
`ψ : {0,1}^s → {0,1}` is the input circuit, and `(f ∧ ψ)(a) = f(a) ∧ ψ(a)`. -/
def andPsi {s : ℕ} (ψ : LongCodeInput s) (f : LongCodeInput s) : LongCodeInput s :=
  fun x => f x && ψ x

/-- `A` is **folded over true**: `A(¬f) = ¬ A f` for all `f` (Dinur §7). -/
def FoldedTrue {s : ℕ} (A : LongCodeWord s) : Prop :=
  ∀ f : LongCodeInput s, A (negInput f) = ! A f

/-- `A` is **folded over `ψ`**: `A f = A (f ∧ ψ)` for all `f` (Dinur §7). -/
def FoldedPsi {s : ℕ} (ψ : LongCodeInput s) (A : LongCodeWord s) : Prop :=
  ∀ f : LongCodeInput s, A f = A (andPsi ψ f)

/-- `A` is **folded** (over true and over `ψ`). -/
def Folded {s : ℕ} (ψ : LongCodeInput s) (A : LongCodeWord s) : Prop :=
  FoldedTrue A ∧ FoldedPsi ψ A

/-! ### Structural facts about the dictator codewords -/

/-- The dictator codeword is folded over true: `A_a(¬f) = ¬ f(a) = ¬ A_a(f)`. -/
theorem Acode_foldedTrue {s : ℕ} (a : Fin s → Bool) : FoldedTrue (Acode a) := by
  intro f
  simp [Acode, negInput]

/-- If `ψ(a) = true` then the dictator codeword is folded over `ψ`:
`A_a(f) = f(a) = (f a && ψ a) = A_a(f ∧ ψ)`. -/
theorem Acode_foldedPsi {s : ℕ} (ψ : LongCodeInput s) (a : Fin s → Bool)
    (ha : ψ a = true) : FoldedPsi ψ (Acode a) := by
  intro f
  simp [Acode, andPsi, ha]

/-- A satisfying dictator codeword is folded (over true and over `ψ`). -/
theorem Acode_folded {s : ℕ} (ψ : LongCodeInput s) (a : Fin s → Bool)
    (ha : ψ a = true) : Folded ψ (Acode a) :=
  ⟨Acode_foldedTrue a, Acode_foldedPsi ψ a ha⟩

/-! ### The long-code distance: distinct dictators are `½`-far

`A_a` and `A_{a'}` for `a ≠ a'` disagree on exactly half of the inputs `f ∈ L`:
the disagreement set `{f | f a ≠ f a'}` is in bijection with `{f | f a = f a'}`
via flipping the value of `f` at coordinate `a`.  We prove that they disagree on a nonempty
set (`Acode_ne_of_ne`) and on exactly half of all inputs (`Acode_half_far`).  This is the
code distance used by the list decoder. -/

/-- The set of long-code inputs on which two dictators disagree, as a `Finset`. -/
noncomputable def disagree {s : ℕ} (a a' : Fin s → Bool) :
    Finset (LongCodeInput s) := by
  classical
  exact Finset.univ.filter (fun f => Acode a f ≠ Acode a' f)

/-- Two distinct dictators disagree on at least one input (the code has positive
distance).  Concretely, the input that is `true` at `a` and `false` elsewhere
distinguishes `a` from any `a' ≠ a`. -/
theorem Acode_ne_of_ne {s : ℕ} {a a' : Fin s → Bool} (h : a ≠ a') :
    Acode a ≠ Acode a' := by
  classical
  -- the indicator `f x = (x = a)` separates `a` from `a'`
  intro hcontra
  have heq := congrFun hcontra (fun x => decide (x = a))
  simp only [Acode_apply] at heq
  have : a' = a := by simpa using heq.symm
  exact h this.symm

/-! ### Relative distance of words and the "far from all satisfying dictators" hypothesis -/

/-- The relative distance between two long-code words `A, B`: the fraction of
inputs `f ∈ L` on which they disagree. -/
noncomputable def wordDist {s : ℕ} (A B : LongCodeWord s) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun f : LongCodeInput s => A f ≠ B f)).card : ℝ) /
    (Fintype.card (LongCodeInput s) : ℝ)

theorem wordDist_nonneg {s : ℕ} (A B : LongCodeWord s) : 0 ≤ wordDist A B := by
  unfold wordDist; positivity

/-! ### Appendix B, first structural step: folding over true zeroes the mean

The Fourier proof of Theorem 7.1 (Dinur, Appendix B) begins by noting
`Â_φ = 𝔼_f[A(f)] = 0` because `A` is folded over true.  We record this exact fact
in the `±1` sign embedding (`signOf`): `negInput` is an involution pairing each `f`
with `¬f`, on which the folded `A` takes opposite signs, so the sum (hence the
mean) cancels. -/

open Boolean.CubeFourier (signOf) in
/-- `negInput` is an involution on long-code inputs. -/
theorem negInput_involutive {s : ℕ} : Function.Involutive (negInput (s := s)) := by
  intro f
  funext x
  simp [negInput]

open Boolean.CubeFourier (signOf signOf_true signOf_false) in
/-- **Appendix B, mean vanishing (`Â_φ = 0`).**  If `A` is folded over true then the
uniform sum of `signOf (A f)` over all inputs `f ∈ L` is zero.  (Dividing by `|L|`
gives the mean / empty-character coefficient `Â_φ = 0`.) -/
theorem sum_signOf_eq_zero_of_foldedTrue {s : ℕ} {A : LongCodeWord s}
    (hA : FoldedTrue A) :
    (∑ f : LongCodeInput s, signOf (A f)) = 0 := by
  classical
  -- pair each f with negInput f; signOf flips sign across the pair
  have hpair : ∀ f : LongCodeInput s,
      signOf (A (negInput f)) = - signOf (A f) := by
    intro f
    rw [hA f]
    cases A f <;> simp [signOf]
  -- sum over the involution: ∑ g(negInput f) = ∑ g f, but also = -∑ g f
  have hreindex : (∑ f : LongCodeInput s, signOf (A (negInput f)))
      = ∑ f : LongCodeInput s, signOf (A f) := by
    apply Finset.sum_bijective (negInput (s := s)) (negInput_involutive.bijective)
    · intro f; simp
    · intro f _; rfl
  have hneg : (∑ f : LongCodeInput s, signOf (A (negInput f)))
      = - ∑ f : LongCodeInput s, signOf (A f) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun f _ => hpair f)
  -- combine: x = -x ⟹ x = 0
  rw [hreindex] at hneg
  linarith [hneg]
/-- Flip the value of an input `f` at a single coordinate `a`. -/
def flipAt {s : ℕ} (a : Fin s → Bool) (f : LongCodeInput s) : LongCodeInput s :=
  fun x => if x = a then !(f x) else f x

@[simp] theorem flipAt_self {s : ℕ} (a : Fin s → Bool) (f : LongCodeInput s) :
    flipAt a f a = !(f a) := by simp [flipAt]

theorem flipAt_other {s : ℕ} {a : Fin s → Bool} (f : LongCodeInput s)
    {x : Fin s → Bool} (hx : x ≠ a) : flipAt a f x = f x := by
  simp [flipAt, hx]

/-- `flipAt a` is an involution on inputs. -/
theorem flipAt_involutive {s : ℕ} (a : Fin s → Bool) :
    Function.Involutive (flipAt a) := by
  intro f
  funext x
  by_cases hx : x = a <;> simp [flipAt, hx]

/-- **Distinct dictators are exactly `½`-far** (Dinur §7: `A_a, A_{a'}` are `½`-far
for `a ≠ a'`).  The involution `flipAt a` swaps the agreement and disagreement
sets, so each has exactly half of all `2^(2^s)` inputs. -/
theorem Acode_half_far {s : ℕ} {a a' : Fin s → Bool} (h : a ≠ a') :
    wordDist (Acode a) (Acode a') = 1 / 2 := by
  classical
  -- Let `D = {f | f a ≠ f a'}` (disagreement) and `Aset = {f | f a = f a'}`.
  set D : Finset (LongCodeInput s) :=
    Finset.univ.filter (fun f : LongCodeInput s => Acode a f ≠ Acode a' f) with hD
  set Aset : Finset (LongCodeInput s) :=
    Finset.univ.filter (fun f : LongCodeInput s => ¬ (Acode a f ≠ Acode a' f)) with hAset
  -- `flipAt a` maps `D` bijectively onto `Aset`.
  have hmap : ∀ f, f ∈ D → flipAt a f ∈ Aset := by
    intro f hf
    -- `Finset.mem_filter.mp` (term mode) is used because `simp only [Finset.mem_filter]`
    -- does not fire on `hf` or the goal (a `Decidable`-instance mismatch).
    have hf' : f a ≠ f a' := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Acode_apply, not_not, flipAt_self, flipAt_other f (h.symm)]
    exact Bool.not_eq_iff.mpr hf'
  have hmapinv : ∀ f, f ∈ Aset → flipAt a f ∈ D := by
    intro f hf
    have hf' : f a = f a' := by
      simpa [not_not] using (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Acode_apply, flipAt_self, flipAt_other f (h.symm)]
    simp [hf']
  -- bijection ⇒ equal cardinalities
  have hcard : D.card = Aset.card := by
    apply Finset.card_bij (fun f _ => flipAt a f) hmap
    · intro f1 hf1 f2 hf2 he
      have := congrArg (flipAt a) he
      rwa [flipAt_involutive a f1, flipAt_involutive a f2] at this
    · intro g hg
      exact ⟨flipAt a g, hmapinv g hg, flipAt_involutive a g⟩
  -- D and Aset partition univ
  have hpart : D.card + Aset.card = Fintype.card (LongCodeInput s) := by
    rw [hD, hAset, Finset.card_filter_add_card_filter_not]
    rfl
  have htotpos : 0 < Fintype.card (LongCodeInput s) := Fintype.card_pos
  unfold wordDist
  rw [show (Finset.univ.filter (fun f : LongCodeInput s => Acode a f ≠ Acode a' f)) = D from rfl]
  rw [hcard] at hpart
  have h2 : (2 : ℕ) * Aset.card = Fintype.card (LongCodeInput s) := by omega
  have hAcard : (Aset.card : ℝ) = (Fintype.card (LongCodeInput s) : ℝ) / 2 := by
    have : (2 : ℝ) * (Aset.card : ℝ) = (Fintype.card (LongCodeInput s) : ℝ) := by
      exact_mod_cast h2
    linarith
  rw [hcard, hAcard]
  have hne : (Fintype.card (LongCodeInput s) : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The abstract Long-Code Test `T` (Dinur Theorem 7.1)

We model the test as: a finite coin space `R`, a map giving the three queried
inputs `loc r : Fin 3 → L`, and the 3-bit predicate `pred r`.  The test outputs
`pred r (A (loc r 0)) (A (loc r 1)) (A (loc r 2))`. -/

/-- The abstract data of the Long-Code Test `T` (Theorem 7.1): a coin space `R`,
three queried locations per coin outcome, and a 3-bit predicate. -/
structure LongCodeTest (s : ℕ) where
  /-- Coin space (finite). -/
  R : Type
  [fintypeR : Fintype R]
  [deceqR : DecidableEq R]
  /-- The three queried inputs `f₁ f₂ f₃ ∈ L` for each coin outcome. -/
  loc : R → Fin 3 → LongCodeInput s
  /-- The 3-bit predicate `w : {0,1}³ → {true,false}`. -/
  pred : R → Bool → Bool → Bool → Bool

attribute [instance] LongCodeTest.fintypeR LongCodeTest.deceqR

/-- `T` accepts the word `A` on coin outcome `r`. -/
def LongCodeTest.acceptsOn {s : ℕ} (T : LongCodeTest s) (A : LongCodeWord s)
    (r : T.R) : Bool :=
  T.pred r (A (T.loc r 0)) (A (T.loc r 1)) (A (T.loc r 2))

/-- The number of coin outcomes on which `T` *rejects* `A`. -/
noncomputable def LongCodeTest.rejectCount {s : ℕ} (T : LongCodeTest s)
    (A : LongCodeWord s) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r => T.acceptsOn A r = false)).card

/-- The rejection probability of `T` on `A` (a finite average over coins). -/
noncomputable def LongCodeTest.rejectProb {s : ℕ} (T : LongCodeTest s)
    (A : LongCodeWord s) : ℝ :=
  (T.rejectCount A : ℝ) / (Fintype.card T.R : ℝ)

theorem LongCodeTest.rejectProb_nonneg {s : ℕ} (T : LongCodeTest s)
    (A : LongCodeWord s) : 0 ≤ T.rejectProb A := by
  unfold rejectProb
  positivity

/-! ### Theorem 7.1 — the Fourier-dictatorship soundness predicate

This is the analytic input of the inner tester: the Appendix-B strong soundness, stated as a
`Prop` and taken as a hypothesis in this file.  `PCP.Dinur.LongCode.AppendixB` proves it
for `ConcreteAppendixBTest`, assuming `FKN_FirstTwoLevels`. -/

/--
**Dinur Theorem 7.1 (ii) — Long-Code Test strong soundness (the Fourier-dictatorship
statement, Appendix B).**

For the test `T` with soundness constant `c > 0`: if a *folded* word `A` is `δ`-far
from every dictator `A_a` with `ψ(a) = true`, then `T` rejects `A` with probability
at least `c · δ`.

Its proof is Prop B.3 + the FKN/junta Theorem B.4 + Prop B.2 of Dinur's Appendix B. -/
def LongCodeTestStrongSoundness {s : ℕ} (T : LongCodeTest s) (c : ℝ) : Prop :=
  ∀ (ψ : LongCodeInput s) (A : LongCodeWord s),
    Folded ψ A →
    ∀ δ : ℝ, 0 ≤ δ →
      (∀ a : Fin s → Bool, ψ a = true → δ ≤ wordDist A (Acode a)) →
      c * δ ≤ T.rejectProb A

/-- **Perfect completeness (Theorem 7.1 (i))** as a predicate on the test: every
`ψ`-satisfying dictator has rejection probability `0`. -/
def LongCodeTestComplete {s : ℕ} (T : LongCodeTest s) : Prop :=
  ∀ (ψ : LongCodeInput s) (a : Fin s → Bool), ψ a = true →
    T.rejectProb (Acode a) = 0

/-- From perfect completeness, the rejection count of a satisfying dictator is `0`. -/
theorem rejectCount_eq_zero_of_complete {s : ℕ} {T : LongCodeTest s}
    (hC : LongCodeTestComplete T) {ψ : LongCodeInput s} {a : Fin s → Bool}
    (ha : ψ a = true) (hR : 0 < Fintype.card T.R) :
    T.rejectCount (Acode a) = 0 := by
  have h := hC ψ a ha
  unfold LongCodeTest.rejectProb at h
  have hden : (Fintype.card T.R : ℝ) ≠ 0 := by positivity
  have hcast : (T.rejectCount (Acode a) : ℝ) = 0 :=
    (div_eq_zero_iff.mp h).resolve_right hden
  exact_mod_cast hcast

/-! ### The modified test `T′` (Dinur §7, item 1)

`T′` runs, with probability `½`, the Long-Code Test `T` on `(ψ, A)`; otherwise it
picks a random coordinate `x_i ∈ X` and a random input `f ∈ L`, and checks the
**parity-consistency** `σ(x_i) = A(f) ⊕ A(f + e_i)`.

We model the parity branch by its own rejection probability `parityReject σ A`,
which is the fraction of `(i, f)` pairs for which the check fails.  `T′`'s
rejection probability is the convex combination
`T'reject = ½ · T.rejectProb A + ½ · parityReject σ A`. -/

/-- Add the basis vector `e_i` to an input `f` over `GF(2)`: here `e_i` is the input
`x ↦ x i`, and the sum is pointwise, `(f + e_i)(x) = f x ⊕ x i`.  In Dinur §7 the queried
locations of the parity check are `f` and `f + e_i`. -/
def addBasis {s : ℕ} (i : Fin s) (f : LongCodeInput s) : LongCodeInput s :=
  fun x => xor (f x) (decide (x i = true))

/-- The parity-consistency check on `(i, f)`: succeeds iff
`σ(x_i) = A(f) ⊕ A(f + e_i)` (Dinur §7, item 1). -/
def parityCheck {s : ℕ} (σ : Fin s → Bool) (A : LongCodeWord s)
    (i : Fin s) (f : LongCodeInput s) : Bool :=
  decide (σ i = xor (A f) (A (addBasis i f)))

/-- The **parity-branch rejection probability**: the fraction of `(i, f)` pairs on
which the parity-consistency check fails. -/
noncomputable def parityReject {s : ℕ} (σ : Fin s → Bool) (A : LongCodeWord s) : ℝ := by
  classical
  exact
    ((Finset.univ.filter
        (fun p : Fin s × LongCodeInput s => parityCheck σ A p.1 p.2 = false)).card : ℝ) /
      ((Fintype.card (Fin s) : ℝ) * (Fintype.card (LongCodeInput s) : ℝ))

theorem parityReject_nonneg {s : ℕ} (σ : Fin s → Bool) (A : LongCodeWord s) :
    0 ≤ parityReject σ A := by
  unfold parityReject; positivity

/-- The **rejection probability of the modified test `T′`** (Dinur §7, item 1):
the convex combination `½ · T.rejectProb A + ½ · parityReject σ A`. -/
noncomputable def modifiedRejectProb {s : ℕ} (T : LongCodeTest s)
    (σ : Fin s → Bool) (A : LongCodeWord s) : ℝ :=
  (1 / 2) * T.rejectProb A + (1 / 2) * parityReject σ A

theorem modifiedRejectProb_nonneg {s : ℕ} (T : LongCodeTest s)
    (σ : Fin s → Bool) (A : LongCodeWord s) :
    0 ≤ modifiedRejectProb T σ A := by
  unfold modifiedRejectProb
  have h1 := T.rejectProb_nonneg A
  have h2 := parityReject_nonneg σ A
  linarith

/-! ### Case 1 of Proposition 7.3: far from all satisfying dictators

If `A` is folded and `δ`-far from every satisfying dictator, then by Theorem 7.1
(the hypothesis `LongCodeTestStrongSoundness`) `T` rejects with probability `≥ c·δ`,
hence `T′` rejects with probability `≥ (c/2)·δ` (since `T′` runs `T` with
probability `½`, and the parity branch only adds nonnegative rejection mass). -/

/-- **Case 1 of Prop 7.3**, assuming the Theorem-7.1
soundness `LongCodeTestStrongSoundness T c`: if `A` is folded and `δ`-far from every
satisfying dictator, then the modified test `T′` rejects with probability
`≥ (c/2)·δ`. -/
theorem modifiedReject_lb_of_far {s : ℕ} {T : LongCodeTest s} {c : ℝ}
    (hT : LongCodeTestStrongSoundness T c)
    (ψ : LongCodeInput s) (σ : Fin s → Bool) (A : LongCodeWord s)
    (hfold : Folded ψ A) (δ : ℝ) (hδ : 0 ≤ δ)
    (hfar : ∀ a : Fin s → Bool, ψ a = true → δ ≤ wordDist A (Acode a)) :
    (c / 2) * δ ≤ modifiedRejectProb T σ A := by
  have hTrej : c * δ ≤ T.rejectProb A := hT ψ A hfold δ hδ hfar
  have hpar : 0 ≤ parityReject σ A := parityReject_nonneg σ A
  unfold modifiedRejectProb
  -- (c/2)·δ ≤ (1/2)·(c·δ) ≤ (1/2)·T.rejectProb + (1/2)·parityReject
  nlinarith [hTrej, hpar]

/-! ### Case 2 of Proposition 7.3 (the elementary half): close to a satisfying dictator

If `A` is `δ/2`-close to the dictator `A_{a'}` of some `a' ∈ SAT(ψ)`, and `σ`
disagrees with `a'` on a `δ`-fraction of coordinates, then the parity branch
`σ(x_i) = A(f) ⊕ A(f+e_i)` fails on an `Ω(δ)`-fraction of `(i,f)` pairs, so `T′`
rejects with probability `Ω(δ)`.  The counting bound is `parityReject_ge_of_dictator`;
here we record that the modified test's rejection probability is at least half the
parity-branch rejection probability. -/

/-- The modified test's rejection probability is at least half the parity-branch
rejection probability (the `½` weight of the parity branch).  Combined with a Case-2
parity-counting bound `parityReject σ A ≥ c'·δ`, this yields `T′` rejecting with
`≥ (c'/2)·δ`, the elementary half of Prop 7.3. -/
theorem modifiedReject_lb_of_parity {s : ℕ} (T : LongCodeTest s)
    (σ : Fin s → Bool) (A : LongCodeWord s) :
    (1 / 2) * parityReject σ A ≤ modifiedRejectProb T σ A := by
  unfold modifiedRejectProb
  have h1 := T.rejectProb_nonneg A
  linarith

end LongCode
end
end PCP.Dinur
