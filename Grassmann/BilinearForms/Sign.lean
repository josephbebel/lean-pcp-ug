import Grassmann.BilinearForms.Basic

/-!
# Sign-valued functions

This file defines `Sign`, the subtype `{−1, 1}` of `ℝ` used as the codomain of Boolean functions
in this component, with pointwise negation, its structure as a two-element commutative group, and
its finiteness. Since a sign is a real number, sign functions can be averaged and Fourier-expanded
directly, and the negation of a Boolean function is again a sign function.
-/

namespace Grassmann.BilinearForms
section

/-- A real number belonging to the two-point set `{−1, 1}`. -/
def IsSign (x : ℝ) : Prop := x = -1 ∨ x = 1

/-- The codomain `{−1, 1}` used by Boolean sign functions. -/
abbrev Sign := {x : ℝ // IsSign x}

instance : Neg Sign where
  neg x := ⟨-x.1, by
    rcases x.2 with h | h
    · right
      rw [h]
      norm_num
    · left
      rw [h]⟩

@[simp] theorem Sign.coe_neg (x : Sign) : ((-x : Sign) : ℝ) = -x := by
  rfl

@[simp] theorem Sign.neg_neg (x : Sign) : - -x = x := by
  apply Subtype.ext
  simp

/-- Multiplication preserves the two-point sign set. -/
instance : Mul Sign where
  mul x y := ⟨x.1 * y.1, by
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · right
      rw [hx, hy]
      norm_num
    · left
      rw [hx, hy]
      norm_num
    · left
      rw [hx, hy]
      norm_num
    · right
      rw [hx, hy]
      norm_num⟩

/-- The positive sign is the multiplicative identity. -/
instance : One Sign where
  one := ⟨1, Or.inr rfl⟩

/-- Every sign is its own multiplicative inverse. -/
instance : Inv Sign where
  inv x := x

/-- The signs form the two-element commutative multiplicative group. -/
instance : CommGroup Sign where
  mul_assoc a b c := by
    apply Subtype.ext
    exact mul_assoc _ _ _
  one_mul a := by
    apply Subtype.ext
    exact one_mul _
  mul_one a := by
    apply Subtype.ext
    exact mul_one _
  inv_mul_cancel a := by
    apply Subtype.ext
    change a.1 * a.1 = 1
    rcases a.2 with ha | ha <;> rw [ha] <;> norm_num
  mul_comm a b := by
    apply Subtype.ext
    exact mul_comm _ _

/-- The sign type is finite. -/
instance : Finite Sign := Finite.of_injective (fun x : Sign ↦ x.1 = -1) (by
  intro x y h
  apply Subtype.ext
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
  · exact hx.trans hy.symm
  · exfalso
    norm_num [hx, hy] at h
  · exfalso
    norm_num [hx, hy] at h
  · exact hx.trans hy.symm)

@[simp] theorem Sign.coe_one : ((1 : Sign) : ℝ) = 1 := by
  rfl

@[simp] theorem Sign.coe_mul (x y : Sign) : ((x * y : Sign) : ℝ) = x * y := by
  rfl

@[simp] theorem Sign.mul_self (x : Sign) : x * x = 1 := by
  exact inv_mul_cancel x

/-- Pointwise negation of a sign-valued function. -/
def negateSignFunction {α : Type*} (f : α → Sign) : α → Sign :=
  fun x => -f x

@[simp] theorem negateSignFunction_apply {α : Type*} (f : α → Sign) (x : α) :
    negateSignFunction f x = -f x := by
  rfl

@[simp] theorem negateSignFunction_involutive {α : Type*} (f : α → Sign) :
    negateSignFunction (negateSignFunction f) = f := by
  funext x
  simp [negateSignFunction]

end
end Grassmann.BilinearForms
