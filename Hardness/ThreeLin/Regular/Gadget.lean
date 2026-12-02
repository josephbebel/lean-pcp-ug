import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Local gadgets for the regularization of `3`-Lin

Two constant-size systems of homogeneous three-variable equations over `ZMod 2`:

* the **pad** `padEqs` (22 equations, interface `none` plus 13 private variables): the interface
  occurs in exactly one equation, every private variable in exactly five, three distinct variables
  per equation, two equations share at most one variable, and every interface value extends to a
  solution (`padSol` is a solution with interface `1`);
* the **equality core** `coreEqs` (4 equations on interfaces `x = inl false`, `y = inl true` and
  five private variables): every solution has `x = y` (the four equations sum to `x + y = 0`), and
  `x = y = t` extends to a solution (`coreSol t`).  `x` occurs only in equation `0`, `y` only in
  equation `1`, each private variable in exactly two equations.

The pad was found by computer search and is verified here by `decide`.
-/

namespace Hardness.ThreeLin.Regular

/-- An equation `x_a + x_b + x_c = r` over `ZMod 2`. -/
structure Tri (V : Type*) where
  a : V
  b : V
  c : V
  r : ZMod 2
deriving DecidableEq

namespace Tri

variable {V W : Type*}

/-- The set `{a, b, c}` of variables of the equation. -/
def vars [DecidableEq V] (t : Tri V) : Finset V := {t.a, t.b, t.c}

/-- The assignment `x` satisfies the equation: `x a + x b + x c = r`. -/
def Sat (x : V → ZMod 2) (t : Tri V) : Prop := x t.a + x t.b + x t.c = t.r

instance (x : V → ZMod 2) (t : Tri V) : Decidable (t.Sat x) := by
  unfold Sat; infer_instance

/-- The equation with its variables renamed along `f`. -/
def map (f : V → W) (t : Tri V) : Tri W := ⟨f t.a, f t.b, f t.c, t.r⟩

@[simp] theorem sat_map (f : V → W) (x : W → ZMod 2) (t : Tri V) :
    (t.map f).Sat x ↔ t.Sat (x ∘ f) := Iff.rfl

theorem vars_map [DecidableEq V] [DecidableEq W] (f : V → W) (t : Tri V) :
    (t.map f).vars = t.vars.image f := by
  simp [vars, map, Finset.image_insert]

theorem mem_vars [DecidableEq V] {t : Tri V} {v : V} : v ∈ t.vars ↔ v = t.a ∨ v = t.b ∨ v = t.c := by
  simp [vars]

end Tri

/-! ## The pad -/

/-- The pad's local variables: `none` is the interface. -/
abbrev PadLoc := Option (Fin 13)

/-- The 22 pad equations (all with right-hand side `0`). -/
def padEqs : Fin 22 → Tri PadLoc := ![
  ⟨some 3, some 11, some 5, 0⟩, ⟨some 0, some 2, some 4, 0⟩, ⟨some 8, some 7, some 1, 0⟩,
  ⟨some 6, some 12, some 9, 0⟩, ⟨some 10, some 8, some 2, 0⟩, ⟨some 11, some 1, some 9, 0⟩,
  ⟨some 5, some 6, some 7, 0⟩, ⟨some 12, some 3, some 4, 0⟩, ⟨some 10, some 0, some 9, 0⟩,
  ⟨some 8, some 0, some 12, 0⟩, ⟨some 6, some 4, some 11, 0⟩, ⟨some 1, some 2, some 3, 0⟩,
  ⟨some 7, some 10, some 3, 0⟩, ⟨some 5, some 0, some 1, 0⟩, ⟨some 10, some 4, some 5, 0⟩,
  ⟨some 2, some 9, some 7, 0⟩, ⟨some 12, some 11, none, 0⟩, ⟨some 5, some 12, some 2, 0⟩,
  ⟨some 8, some 6, some 3, 0⟩, ⟨some 8, some 4, some 9, 0⟩, ⟨some 1, some 6, some 10, 0⟩,
  ⟨some 7, some 11, some 0, 0⟩]

/-- A pad solution with interface value `1`. -/
def padSolOne : PadLoc → ZMod 2
  | none => 1
  | some k => ![1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0] k

/-- The pad solution with interface value `t`. -/
def padSol (t : ZMod 2) : PadLoc → ZMod 2 := fun u => t * padSolOne u

theorem pad_rhs (i : Fin 22) : (padEqs i).r = 0 := by revert i; decide

theorem pad_distinct (i : Fin 22) :
    (padEqs i).a ≠ (padEqs i).b ∧ (padEqs i).a ≠ (padEqs i).c ∧ (padEqs i).b ≠ (padEqs i).c := by
  revert i; decide

theorem pad_thin (i j : Fin 22) (h : i ≠ j) :
    ((padEqs i).vars ∩ (padEqs j).vars).card ≤ 1 := by
  revert i j; decide

theorem pad_deg_some (k : Fin 13) :
    (Finset.univ.filter fun i => some k ∈ (padEqs i).vars).card = 5 := by
  revert k; decide

theorem pad_deg_none : (Finset.univ.filter fun i => none ∈ (padEqs i).vars).card = 1 := by
  decide

theorem padSolOne_sat (i : Fin 22) : (padEqs i).Sat padSolOne := by
  revert i; decide

theorem padSol_sat (t : ZMod 2) (i : Fin 22) : (padEqs i).Sat (padSol t) := by
  have h := padSolOne_sat i
  have hr := pad_rhs i
  unfold Tri.Sat at h ⊢
  simp only [padSol]
  rw [hr] at h ⊢
  rw [← mul_add, ← mul_add, h, mul_zero]

@[simp] theorem padSol_none (t : ZMod 2) : padSol t none = t := by simp [padSol, padSolOne]

/-! ## The equality core -/

/-- The core's local variables: `inl false = x`, `inl true = y`, `inr k` private. -/
abbrev CoreLoc := Bool ⊕ Fin 5

/-- The four core equations, writing `a, b, c, d, e` for the private variables `inr 0, …, inr 4`:
`x + a + b = 0`, `y + c + d = 0`, `a + c + e = 0`, `b + d + e = 0`. -/
def coreEqs : Fin 4 → Tri CoreLoc := ![
  ⟨.inl false, .inr 0, .inr 1, 0⟩, ⟨.inl true, .inr 2, .inr 3, 0⟩,
  ⟨.inr 0, .inr 2, .inr 4, 0⟩, ⟨.inr 1, .inr 3, .inr 4, 0⟩]

/-- The core solution with `x = y = t`. -/
def coreSol (t : ZMod 2) : CoreLoc → ZMod 2
  | .inl _ => t
  | .inr k => if k = 0 ∨ k = 2 then t else 0

theorem coreSol_sat (t : ZMod 2) (i : Fin 4) : (coreEqs i).Sat (coreSol t) := by
  revert t i; decide

/-- Every solution of the equality core has `x = y`: the four equations sum to `x + y = 0`. -/
theorem core_sound (A : CoreLoc → ZMod 2) (h : ∀ i, (coreEqs i).Sat A) :
    A (.inl false) = A (.inl true) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Tri.Sat, coreEqs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have hsum : A (.inl false) + A (.inl true) = 0 := by
    have : A (.inl false) + A (.inl true) =
        (A (.inl false) + A (.inr 0) + A (.inr 1)) + (A (.inl true) + A (.inr 2) + A (.inr 3)) +
        (A (.inr 0) + A (.inr 2) + A (.inr 4)) + (A (.inr 1) + A (.inr 3) + A (.inr 4)) := by
      ring_nf
      have h2' : (2 : ZMod 2) = 0 := rfl
      simp [h2']
    rw [this, h0, h1, h2, h3]; rfl
  have := congrArg (· + A (.inl true)) hsum
  simp only [zero_add, add_assoc] at this
  rw [← this]
  have h2' : A (.inl true) + A (.inl true) = 0 := by
    rw [← two_mul]; exact mul_eq_zero_of_left rfl _
  rw [h2', add_zero]

theorem core_rhs (i : Fin 4) : (coreEqs i).r = 0 := by revert i; decide

theorem core_distinct (i : Fin 4) :
    (coreEqs i).a ≠ (coreEqs i).b ∧ (coreEqs i).a ≠ (coreEqs i).c ∧
      (coreEqs i).b ≠ (coreEqs i).c := by
  revert i; decide

theorem core_x_mem (i : Fin 4) : (.inl false : CoreLoc) ∈ (coreEqs i).vars ↔ i = 0 := by
  revert i; decide

theorem core_y_mem (i : Fin 4) : (.inl true : CoreLoc) ∈ (coreEqs i).vars ↔ i = 1 := by
  revert i; decide

theorem core_deg_aux (k : Fin 5) :
    (Finset.univ.filter fun i => (.inr k : CoreLoc) ∈ (coreEqs i).vars).card = 2 := by
  revert k; decide

/-- Private variables of two distinct core equations: at most one in common. -/
theorem core_thin_aux (i j : Fin 4) (h : i ≠ j) :
    (((coreEqs i).vars ∩ (coreEqs j).vars).filter fun u => u.isRight = true).card ≤ 1 := by
  revert i j; decide

/-- Each core equation has at most one interface variable. -/
theorem core_iface_le (i : Fin 4) : ((coreEqs i).vars.filter fun u => u.isLeft = true).card ≤ 1 := by
  revert i; decide

end Hardness.ThreeLin.Regular
