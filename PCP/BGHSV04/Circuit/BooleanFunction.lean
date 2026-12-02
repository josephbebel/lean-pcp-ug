import Mathlib.Data.Bool.Basic
import Mathlib.Tactic
import Mathlib.Logic.Function.Basic

import PCP.BGHSV04.Circuit.Basic

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open Classical

namespace PCP.BGHSV04.TwoIndex

variable {nVars : ℕ}

/-!
# Two-dependence of Boolean functions

A Boolean function `f` of the variables `Fin nVars` is two-dependent (`isTwoDependent`) if, for
every two distinct variables, its four restrictions fixing those two variables are pairwise
distinct; it is strongly two-dependent (`isStronglyTwoDependent`) if this persists, on the free
variables, under every restriction fixing at most `nVars - k` variables. This file defines these
notions and proves their elementary consequences: a two-dependent function depends on every
variable, is not a function of a single variable, and is not constant.

The definitions concern functions on variable labels only, and do not involve the node indexing
`nNodes` of a circuit.
-/

/-- Restrict a Boolean function by fixing two variables to constants. -/
def restrictTwoVars (f : (Fin nVars → Bool) → Bool) (i j : Fin nVars) (a b : Bool) :
    (Fin nVars → Bool) → Bool :=
  fun σ => f (fun k => if k = i then a else if k = j then b else σ k)

/-- `f` is two-dependent: for any distinct `i, j`, the four restrictions fixing `(i, j)` are
pairwise distinct. -/
def isTwoDependent (f : (Fin nVars → Bool) → Bool) : Prop :=
  ∀ i j : Fin nVars, i ≠ j →
    let f00 := restrictTwoVars f i j false false
    let f01 := restrictTwoVars f i j false true
    let f10 := restrictTwoVars f i j true false
    let f11 := restrictTwoVars f i j true true
    f00 ≠ f01 ∧ f00 ≠ f10 ∧ f00 ≠ f11 ∧ f01 ≠ f10 ∧ f01 ≠ f11 ∧ f10 ≠ f11

/-- If `f` is two-dependent, then any two distinct 2-variable restrictions are different. -/
lemma isTwoDependent_contradiction
    {f : (Fin nVars → Bool) → Bool} {i j : Fin nVars} {a b c d : Bool}
    (h_2d :
      let f00 := restrictTwoVars f i j false false
      let f01 := restrictTwoVars f i j false true
      let f10 := restrictTwoVars f i j true false
      let f11 := restrictTwoVars f i j true true
      f00 ≠ f01 ∧ f00 ≠ f10 ∧ f00 ≠ f11 ∧ f01 ≠ f10 ∧ f01 ≠ f11 ∧ f10 ≠ f11)
    (h_eq : restrictTwoVars f i j a b = restrictTwoVars f i j c d)
    (h_ne : (a, b) ≠ (c, d)) : False := by
  obtain ⟨h00_01, h00_10, h00_11, h01_10, h01_11, h10_11⟩ := h_2d
  match a, b, c, d with
  | false, false, false, false => exact h_ne rfl
  | false, false, false, true => exact h00_01 h_eq
  | false, false, true, false => exact h00_10 h_eq
  | false, false, true, true => exact h00_11 h_eq
  | false, true, false, false => exact h00_01 h_eq.symm
  | false, true, false, true => exact h_ne rfl
  | false, true, true, false => exact h01_10 h_eq
  | false, true, true, true => exact h01_11 h_eq
  | true, false, false, false => exact h00_10 h_eq.symm
  | true, false, false, true => exact h01_10 h_eq.symm
  | true, false, true, false => exact h_ne rfl
  | true, false, true, true => exact h10_11 h_eq
  | true, true, false, false => exact h00_11 h_eq.symm
  | true, true, false, true => exact h01_11 h_eq.symm
  | true, true, true, false => exact h10_11 h_eq.symm
  | true, true, true, true => exact h_ne rfl

/-- If `f` is 2-dependent, then `f` depends on every variable.

`h_indep` encodes “`f` does not depend on `i`”, i.e. changing only the `i`-th input cannot change
the output. This contradicts 2-dependence by comparing `restrictTwoVars f i j false b` and
`restrictTwoVars f i j true b` for some `j ≠ i`.
-/
lemma isTwoDependent_depends_on_all {f : (Fin nVars → Bool) → Bool}
    (hf : isTwoDependent (nVars := nVars) f) (hn : nVars ≥ 2) (i : Fin nVars)
    (h_indep : ∀ σ₁ σ₂, (∀ j, j ≠ i → σ₁ j = σ₂ j) → f σ₁ = f σ₂) :
    False := by
  classical
  -- Pick another variable `j ≠ i`.
  let i0 : Fin nVars := ⟨0, by omega⟩
  let i1 : Fin nVars := ⟨1, by omega⟩
  have i0_ne_i1 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := by
      simpa [i0, i1] using congrArg Fin.val h
    omega
  have ⟨j, hj⟩ : ∃ j : Fin nVars, j ≠ i := by
    by_cases hi0 : i = i0
    · refine ⟨i1, ?_⟩
      subst hi0
      exact i0_ne_i1.symm
    · refine ⟨i0, ?_⟩
      exact Ne.symm hi0

  -- Get the 2-dependence condition for `i, j`.
  have h_distinct := hf i j hj.symm

  -- Show the restrictions that differ only at `i` are equal (contradiction).
  have h_f00_eq_f10 : restrictTwoVars (nVars := nVars) f i j false false =
      restrictTwoVars (nVars := nVars) f i j true false := by
    ext σ
    unfold restrictTwoVars
    apply h_indep
    intro k hk
    simp [hk]

  exact h_distinct.2.1 h_f00_eq_f10

/-- A two-dependent function is not a function of a single variable.

The dual of `isTwoDependent_depends_on_all`: that lemma rules out `f` ignoring some variable, this
one rules out `f` reading only one. If `f σ = F (σ i)` then `f` ignores every `j ≠ i`, and
`nVars ≥ 2` supplies such a `j`.

This excludes the degenerate case of an output gate whose two inputs are the *same variable-node*
`x`: such a gate computes `label.eval (σ x) (σ x)`, a function of `σ x` alone. -/
lemma isTwoDependent_not_unary {f : (Fin nVars → Bool) → Bool}
    (hf : isTwoDependent (nVars := nVars) f) (hn : nVars ≥ 2) (i : Fin nVars)
    {F : Bool → Bool} (hF : ∀ σ, f σ = F (σ i)) :
    False := by
  classical
  have hcard : 1 < Fintype.card (Fin nVars) := by
    simpa using (by omega : 1 < nVars)
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  refine isTwoDependent_depends_on_all (nVars := nVars) hf hn j ?_
  intro σ₁ σ₂ h
  rw [hF σ₁, hF σ₂, h i (Ne.symm hj)]

/-- Variable labels fixed by a restriction. -/
def FixedSet (ρ : Circuit.Restriction nVars) : Finset (Fin nVars) :=
  Finset.univ.filter fun i => ρ i ≠ none

lemma mem_FixedSet_iff {ρ : Circuit.Restriction nVars} {i : Fin nVars} :
    i ∈ FixedSet (nVars := nVars) ρ ↔ ρ i ≠ none := by
  simp [FixedSet, Finset.mem_filter]

/-- Two-dependence relative to a set `free` of variables: for any two distinct variables in
`free`, the four restrictions on them are pairwise distinct.

A restricted function `F|_θ` is modelled as a function of all `nVars` coordinates that ignores the
coordinates fixed by `θ`. Such a function cannot be two-dependent over all labels, so two-dependence
of `F|_θ` is asked only over the free variables. -/
def isTwoDependentOn (f : (Fin nVars → Bool) → Bool) (free : Finset (Fin nVars)) : Prop :=
  ∀ i j : Fin nVars, i ∈ free → j ∈ free → i ≠ j →
    let f00 := restrictTwoVars f i j false false
    let f01 := restrictTwoVars f i j false true
    let f10 := restrictTwoVars f i j true false
    let f11 := restrictTwoVars f i j true true
    f00 ≠ f01 ∧ f00 ≠ f10 ∧ f00 ≠ f11 ∧ f01 ≠ f10 ∧ f01 ≠ f11 ∧ f10 ≠ f11

/-- Over *all* variables, relative two-dependence is ordinary two-dependence. -/
lemma isTwoDependentOn_univ_iff (f : (Fin nVars → Bool) → Bool) :
    isTwoDependentOn (nVars := nVars) f Finset.univ ↔ isTwoDependent (nVars := nVars) f := by
  constructor
  · intro h i j hij; exact h i j (Finset.mem_univ i) (Finset.mem_univ j) hij
  · intro h i j _ _ hij; exact h i j hij

/-- Relative two-dependence is antitone in the variable set. -/
lemma isTwoDependentOn_mono {f : (Fin nVars → Bool) → Bool} {s t : Finset (Fin nVars)}
    (hst : s ⊆ t) (h : isTwoDependentOn (nVars := nVars) f t) :
    isTwoDependentOn (nVars := nVars) f s :=
  fun i j hi hj hij => h i j (hst hi) (hst hj) hij

/-- A function two-dependent on `free` is not constant, as soon as `free` has two elements.

A gate-elimination argument uses it this way: after fixing some gates the output becomes
constant, which contradicts two-dependence on the remaining variables. -/
lemma isTwoDependentOn_not_const {f : (Fin nVars → Bool) → Bool} {free : Finset (Fin nVars)}
    (hf : isTwoDependentOn (nVars := nVars) f free) (hcard : 1 < free.card)
    {c : Bool} (hconst : ∀ σ, f σ = c) : False := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨h01, _⟩ := hf i j hi hj hij
  exact h01 (by funext σ; simp [restrictTwoVars, hconst])

/-- `(n,k)`-strong two-dependence: every restriction fixing at most `nVars - k` variables leaves
a function that is two-dependent on its free variables `(FixedSet ρ)ᶜ`.

Two-dependence over the free variables only is needed: a restricted function ignores the fixed
coordinates, so it is never `isTwoDependent` over all labels once `ρ` fixes something. -/
def isStronglyTwoDependent (f : (Fin nVars → Bool) → Bool) (k : ℕ) : Prop :=
  ∀ ρ : Circuit.Restriction nVars,
    (FixedSet (nVars := nVars) ρ).card ≤ nVars - k →
    isTwoDependentOn (nVars := nVars) (fun σ => f (fun j => (ρ j).getD (σ j)))
      (FixedSet (nVars := nVars) ρ)ᶜ

/-- Strongly-Two-Dependent implies Two-Dependent (empty restriction: nothing is fixed, so every
variable is free). -/
lemma s2d_implies_2d {f : (Fin nVars → Bool) → Bool} {k : ℕ}
    (h : isStronglyTwoDependent (nVars := nVars) f k) : isTwoDependent (nVars := nVars) f := by
  have hempty : FixedSet (nVars := nVars) (fun _ => none) = ∅ := by simp [FixedSet]
  have h0 := h (fun _ => none) (by simp [hempty])
  rw [hempty] at h0
  simp only [Finset.compl_empty] at h0
  simpa using (isTwoDependentOn_univ_iff (nVars := nVars) f).1 h0

/-- Any restriction fixing at most `n-k` variables leaves a function two-dependent on its free
variables. -/
lemma restriction_2d_of_s2d {f : (Fin nVars → Bool) → Bool} {k : ℕ}
    (hf : isStronglyTwoDependent (nVars := nVars) f k)
    {ρ : Circuit.Restriction nVars}
    (hρ : (FixedSet (nVars := nVars) ρ).card ≤ nVars - k) :
    isTwoDependentOn (nVars := nVars) (fun σ => f (fun j => (ρ j).getD (σ j)))
      (FixedSet (nVars := nVars) ρ)ᶜ :=
  hf ρ hρ

/-- If a restriction fixes `x` to `b`, then additionally updating at `x` is a no-op. -/
lemma update_eq_of_restricted {ρ : Circuit.Restriction nVars} {x : Fin nVars} {b : Bool}
    (hρx : ρ x = some b) (σ : Fin nVars → Bool) :
    Function.update (fun j => (ρ j).getD (σ j)) x b = fun j => (ρ j).getD (σ j) := by
  funext j
  by_cases hj : j = x
  · subst hj
    simp [hρx]
  · simp [Function.update_of_ne hj]


end PCP.BGHSV04.TwoIndex

