import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

import PCP.BGHSV04.Circuit.Basic

/-!
# The U₂ basis

`U₂` is the set of all binary Boolean functions except the two XOR-type gates (`x ^^ y` and its
negation).  Equivalently (`isU2Gate`), a gate is in `U₂` iff it can be written in the normal form

  `u2GateFunc a b c x y = ((x ^^ a) && (y ^^ b)) ^^ c`

for parameters `a b c : Bool`.  This file develops the elementary theory of that normal form
(commutativity, blocking inputs, constant/duplicated-input simplification, cascade composition,
surjectivity) together with the lift of the predicate to whole circuits (`isU2Circuit`).

Nothing here is specific to any particular lower-bound argument.
-/


open scoped Nat
open Finset BigOperators
open Classical

namespace PCP.BGHSV04.TwoIndex

variable {nNodes nVars : ℕ}

/-- On `Bool`, two unequal values are complements. -/
lemma Bool.eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp at h ⊢

/-- The U₂ normal-form gate function `(x, y) ↦ ((x ⊕ a) ∧ (y ⊕ b)) ⊕ c` with parameters `a b c`. -/
def u2GateFunc (a b c : Bool) : Bool → Bool → Bool :=
  fun x y => ((x ^^ a) && (y ^^ b)) ^^ c

/-- Swapping the two inputs of a U₂ gate function swaps its parameters `a` and `b`. -/
lemma u2GateFunc_comm {a b c : Bool} {x y : Bool} :
    u2GateFunc a b c x y = u2GateFunc b a c y x := by
  unfold u2GateFunc
  rw [Bool.and_comm]

/-- Any pair of U₂ gates on the same two inputs has a collision: two distinct input pairs on which
both gates give the same outputs. -/
lemma u2_pair_has_collision {a₁ b₁ c₁ a₂ b₂ c₂ : Bool} :
    ∃ p q : Bool × Bool, p ≠ q ∧
      (u2GateFunc a₁ b₁ c₁ p.1 p.2, u2GateFunc a₂ b₂ c₂ p.1 p.2) =
      (u2GateFunc a₁ b₁ c₁ q.1 q.2, u2GateFunc a₂ b₂ c₂ q.1 q.2) := by
  cases' a₁ with _ _ <;> cases' b₁ with _ _ <;> cases' c₁ with _ _ <;>
  cases' a₂ with _ _ <;> cases' b₂ with _ _ <;> cases' c₂ with _ _
  all_goals {
    first |
      (use (false, false), (false, true); simp only [u2GateFunc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Prod.mk.injEq, true_and, and_true]; trivial) |
      (use (false, false), (true, false); simp only [u2GateFunc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Prod.mk.injEq, true_and, and_true]; trivial) |
      (use (false, false), (true, true); simp only [u2GateFunc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Prod.mk.injEq, true_and, and_true]; trivial) |
      (use (false, true), (true, false); simp only [u2GateFunc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Prod.mk.injEq, true_and, and_true]; trivial) |
      (use (false, true), (true, true); simp only [u2GateFunc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Prod.mk.injEq, true_and, and_true]; trivial) |
      (use (true, false), (true, true); simp only [u2GateFunc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
         and_true]; trivial)
  }

/-- The U₂ basis: all 2-variable Boolean functions except XOR and complement of XOR. -/
def isU2Gate (f : Bool → Bool → Bool) : Prop :=
  ∃ a b c : Bool, f = u2GateFunc a b c

/-- U₂ is closed under swapping the two inputs (`u2GateFunc_comm`), so a statement about the right
input of a gate follows from the same statement about the left input of the mirrored gate. -/
lemma isU2Gate_swap {f : Bool → Bool → Bool} (hf : isU2Gate f) :
    isU2Gate (fun x y => f y x) := by
  obtain ⟨a, b, c, rfl⟩ := hf
  exact ⟨b, a, c, by funext x y; exact u2GateFunc_comm⟩

/-- U₂ excludes exactly XOR and its complement. -/
lemma u2_excludes_xor : ¬isU2Gate xorFun ∧ ¬isU2Gate xnorFun := by
  constructor
  · intro h
    obtain ⟨a, b, c, h_eq⟩ := h
    have contra : xorFun ≠ u2GateFunc a b c := by
      intro h_eq'
      have h00 : xorFun false false = u2GateFunc a b c false false := by rw [h_eq']
      have h01 : xorFun false true = u2GateFunc a b c false true := by rw [h_eq']
      have h10 : xorFun true false = u2GateFunc a b c true false := by rw [h_eq']
      have h11 : xorFun true true = u2GateFunc a b c true true := by rw [h_eq']
      unfold xorFun u2GateFunc at h00 h01 h10 h11
      simp at h00 h01 h10 h11
      cases a <;> cases b <;> cases c <;> simp at h00 h01 h10 h11
    exact contra h_eq
  · intro h
    obtain ⟨a, b, c, h_eq⟩ := h
    have contra : xnorFun ≠ u2GateFunc a b c := by
      intro h_eq'
      have h00 : xnorFun false false = u2GateFunc a b c false false := by rw [h_eq']
      have h01 : xnorFun false true = u2GateFunc a b c false true := by rw [h_eq']
      have h10 : xnorFun true false = u2GateFunc a b c true false := by rw [h_eq']
      have h11 : xnorFun true true = u2GateFunc a b c true true := by rw [h_eq']
      unfold xnorFun u2GateFunc at h00 h01 h10 h11
      simp at h00 h01 h10 h11
      cases a <;> cases b <;> cases c <;> simp at h00 h01 h10 h11
    exact contra h_eq

/-- These common gates are in U₂. -/
lemma common_gates_in_u2 :
  isU2Gate andGate ∧ isU2Gate orGate ∧ isU2Gate nandGate ∧ isU2Gate norGate := by
  constructor
  · use false, false, false
    ext x y; unfold andGate u2GateFunc; simp
  constructor
  · use true, true, true
    ext x y; unfold orGate u2GateFunc; cases x <;> cases y <;> simp
  constructor
  · use false, false, true
    ext x y; unfold nandGate u2GateFunc; cases x <;> cases y <;> simp
  · use true, true, false
    ext x y; unfold norGate u2GateFunc; cases x <;> cases y <;> simp

/-- A `GateLabel` is a U₂ gate if its function has the normal form `u2GateFunc a b c`. -/
def GateLabel.isU2 (label : GateLabel) : Prop := isU2Gate label

/-- A circuit is over U₂ if all its gates use U₂ functions. -/
def isU2Circuit (C : Circuit nNodes nVars) : Prop :=
  ∀ g ∈ C.gates, ∀ label l r, C.node g = NodeKind.gate label l r → GateLabel.isU2 label

/-- U₂ gates can be blocked in the first input position: setting `x = a` makes the output the
constant `c`. -/
lemma u2_gate_blockable_left (a b c : Bool) :
    ∀ y, u2GateFunc a b c a y = c := by
  intro y
  unfold u2GateFunc
  simp

/-- U₂ gates can be blocked in the second input position: setting `y = b` makes the output the
constant `c`. -/
lemma u2_gate_blockable_right (a b c : Bool) :
    ∀ x, u2GateFunc a b c x b = c := by
  intro x
  unfold u2GateFunc
  simp

/-- For U₂ gates, if the first input is at the blocking value, the output is fixed. -/
lemma u2_gate_first_blocks_second (a b c : Bool) (y₁ y₂ : Bool) :
    u2GateFunc a b c a y₁ = u2GateFunc a b c a y₂ := by
  simp [u2GateFunc]

/-- For U₂ gates, if the second input is at the blocking value, the output is fixed. -/
lemma u2_gate_second_blocks_first (a b c : Bool) (x₁ x₂ : Bool) :
    u2GateFunc a b c x₁ b = u2GateFunc a b c x₂ b := by
  simp [u2GateFunc]

/-- If the left input is fixed to a constant, a U₂ gate becomes either:
`c` (constant), identity, or negation of the right input. -/
lemma u2GateFunc_const_left_simplifies (a b c x_const : Bool) :
    (∀ y, u2GateFunc a b c x_const y = c) ∨
    (∀ y, u2GateFunc a b c x_const y = y) ∨
    (∀ y, u2GateFunc a b c x_const y = !y) := by
  by_cases hx : x_const = a
  · left
    intro y
    simpa [hx] using u2_gate_blockable_left (a := a) (b := b) (c := c) y
  · -- Then `x_const = !a`, so the output is `(y ^^ b) ^^ c`, i.e. either `y` or `!y`.
    have hx' : x_const = !a := Bool.eq_not_of_ne (by simpa [eq_comm] using hx)
    right
    cases b <;> cases c
    · left
      intro y
      simp [u2GateFunc, hx']
    · right
      intro y
      simp [u2GateFunc, hx']
    · right
      intro y
      simp [u2GateFunc, hx']
    · left
      intro y
      simp [u2GateFunc, hx']

/-- If the right input is fixed to a constant, a U₂ gate becomes either:
`c` (constant), identity, or negation of the left input. -/
lemma u2GateFunc_const_right_simplifies (a b c y_const : Bool) :
    (∀ x, u2GateFunc a b c x y_const = c) ∨
    (∀ x, u2GateFunc a b c x y_const = x) ∨
    (∀ x, u2GateFunc a b c x y_const = !x) := by
  -- Mirror of the left-input case: `u2GateFunc_comm` turns the gate with its right pin fixed
  -- into the parameter-swapped gate with its *left* pin fixed.
  have hswap : ∀ x, u2GateFunc a b c x y_const = u2GateFunc b a c y_const x :=
    fun _ => u2GateFunc_comm
  rcases u2GateFunc_const_left_simplifies b a c y_const with h | h | h
  · exact Or.inl fun x => (hswap x).trans (h x)
  · exact Or.inr (Or.inl fun x => (hswap x).trans (h x))
  · exact Or.inr (Or.inr fun x => (hswap x).trans (h x))

/-- If both inputs are the same, a U₂ gate becomes either constant, identity, or negation
of that shared input. -/
lemma u2GateFunc_same_inputs_simplifies (a b c : Bool) :
    (∀ x, u2GateFunc a b c x x = c) ∨
    (∀ x, u2GateFunc a b c x x = x) ∨
    (∀ x, u2GateFunc a b c x x = !x) := by
  by_cases hab : a = b
  · subst hab
    right
    cases a <;> cases c
    · left
      intro x
      cases x <;> simp [u2GateFunc]
    · right
      intro x
      cases x <;> simp [u2GateFunc]
    · right
      intro x
      cases x <;> simp [u2GateFunc]
    · left
      intro x
      cases x <;> simp [u2GateFunc]
  · left
    intro x
    cases x <;> cases a <;> cases b <;> cases c <;> simp [u2GateFunc] at hab ⊢

/-- Composition of two U₂ gates in a cascade `v(x, u(x, w))`, where the outer gate reads the shared
input `x` on its left: the result is the constant `c₂` when `x = a₂`, the U₂ gate
`u2GateFunc a₂ (b₁ ⊕ c₁ ⊕ b₂) c₂ x w` when `x ≠ a₂` and `a₁ = a₂`, and the constant
`c₁ ⊕ b₂ ⊕ c₂` otherwise. -/
lemma u2GateFunc_cascade_comp_left (a₁ b₁ c₁ a₂ b₂ c₂ x w : Bool) :
    u2GateFunc a₂ b₂ c₂ x (u2GateFunc a₁ b₁ c₁ x w) =
      if x = a₂ then
        c₂
      else if a₁ = a₂ then
        u2GateFunc a₂ (b₁ ^^ c₁ ^^ b₂) c₂ x w
      else
        (c₁ ^^ b₂ ^^ c₂) := by
  cases a₁ <;> cases a₂ <;> cases x <;> simp [u2GateFunc, Bool.xor_left_comm, Bool.xor_comm]

/-- If both inputs avoid the blocking values, a U₂ gate flips the blocked output `c`. -/
lemma u2GateFunc_eq_not_of_ne_of_ne (a b c x y : Bool) (hx : x ≠ a) (hy : y ≠ b) :
    u2GateFunc a b c x y = !c := by
  cases x <;> cases a <;> cases y <;> cases b <;> cases c <;>
    simp [u2GateFunc] at hx hy ⊢

/-- For any U₂ gate, there exists a blocking input value for each position. -/
lemma u2_gate_has_blocking_input {f : Bool → Bool → Bool} (hf : isU2Gate f) :
    (∃ y_val : Bool, ∃ c : Bool, ∀ x : Bool, f x y_val = c) ∧
    (∃ x_val : Bool, ∃ c : Bool, ∀ y : Bool, f x_val y = c) := by
  obtain ⟨a, b, c, h_eq⟩ := hf
  constructor
  · use b, c
    intro x
    rw [h_eq]
    exact u2_gate_blockable_right a b c x
  · use a, c
    intro y
    rw [h_eq]
    exact u2_gate_blockable_left a b c y

/-- **Every `u2GateFunc` is surjective.** The inner `(x ^^ a) && (y ^^ b)` is an AND of two free
bits, so it takes both Boolean values; XOR-ing with `c` therefore hits `c` and `!c`. Hence for any
target `t` there is an input pair producing it. -/
lemma u2GateFunc_surjective (a b c t : Bool) :
    ∃ x y : Bool, u2GateFunc a b c x y = t := by
  revert a b c t; decide

end PCP.BGHSV04.TwoIndex
