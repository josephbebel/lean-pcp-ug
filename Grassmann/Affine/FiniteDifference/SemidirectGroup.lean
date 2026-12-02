import Grassmann.Affine.Cocycle.CodeDistance

/-!
# The semidirect product of codewords and directions is a group

`Grassmann.Affine.Cocycle.CodeDistance` defines the multiplication
`(p, h) * (q, k) = (x ↦ p (x + k) + q x, h + k)` on pairs of a codeword and a direction. When the
code also contains `0` and is closed under negation (`AdditiveGroupClosure`), this is a group with
identity `(0, 0)` and inverse `(p, h)⁻¹ = (x ↦ -p (x - h), -h)`. The Blum–Luby–Rubinfeld (BLR)
stability theorem for finite groups is applied to this group in `Grassmann.Affine.Cocycle.BLR`.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

namespace FunctionCode

variable [Fintype V] [AddCommGroup V] [AddCommGroup K]

/-- The code contains the zero function and is closed under negation; together with the closure
properties of `FunctionCode`, this makes the semidirect product a group. -/
class AdditiveGroupClosure (C : FunctionCode V K) : Prop where
  zero_mem : C.Code (fun _x : V => 0)
  neg_mem : ∀ ⦃p : V → K⦄, C.Code p → C.Code (fun x : V => -p x)

variable (C : FunctionCode V K)

/-- The identity `(0, 0)` of the semidirect product. -/
def semidirectOne [AdditiveGroupClosure C] : SemidirectElement C :=
  (⟨fun _x : V => 0, AdditiveGroupClosure.zero_mem⟩, 0)

/-- The inverse `(p, h)⁻¹ = (x ↦ -p (x - h), -h)` in the semidirect product. -/
def semidirectInv [AdditiveGroupClosure C]
    (a : SemidirectElement C) : SemidirectElement C :=
  (⟨fun x : V => -a.1.1 (x + -a.2),
      AdditiveGroupClosure.neg_mem (C.translate_mem a.1.2 (-a.2))⟩,
    -a.2)

@[simp]
theorem semidirectOne_fst [AdditiveGroupClosure C] :
    (semidirectOne C).1.1 = fun _x : V => 0 := rfl

@[simp]
theorem semidirectOne_snd [AdditiveGroupClosure C] :
    (semidirectOne C).2 = 0 := rfl

@[simp]
theorem semidirectInv_snd [AdditiveGroupClosure C]
    (a : SemidirectElement C) :
    (semidirectInv C a).2 = -a.2 := rfl

theorem semidirectMul_assoc [AdditiveGroupClosure C]
    (a b c : SemidirectElement C) :
    semidirectMul C (semidirectMul C a b) c =
      semidirectMul C a (semidirectMul C b c) := by
  ext x
  · change
      (a.1.1 ((x + c.2) + b.2) + b.1.1 (x + c.2)) + c.1.1 x =
        a.1.1 (x + (b.2 + c.2)) + (b.1.1 (x + c.2) + c.1.1 x)
    have hx : x + c.2 + b.2 = x + (b.2 + c.2) := by
      ac_rfl
    rw [hx]
    ac_rfl
  · change a.2 + b.2 + c.2 = a.2 + (b.2 + c.2)
    ac_rfl

theorem semidirectOne_mul [AdditiveGroupClosure C]
    (a : SemidirectElement C) :
    semidirectMul C (semidirectOne C) a = a := by
  ext x <;> simp [semidirectMul, semidirectOne]

theorem semidirectMul_one [AdditiveGroupClosure C]
    (a : SemidirectElement C) :
    semidirectMul C a (semidirectOne C) = a := by
  ext x <;> simp [semidirectMul, semidirectOne]

theorem semidirectInv_mul_self [AdditiveGroupClosure C]
    (a : SemidirectElement C) :
    semidirectMul C (semidirectInv C a) a = semidirectOne C := by
  ext x
  · change -a.1.1 ((x + a.2) + -a.2) + a.1.1 x = 0
    have hx : (x + a.2) + -a.2 = x := by
      simp
    rw [hx]
    simp
  · change -a.2 + a.2 = (0 : V)
    simp

instance [AdditiveGroupClosure C] : Group (SemidirectElement C) where
  mul := semidirectMul C
  one := semidirectOne C
  inv := semidirectInv C
  mul_assoc := semidirectMul_assoc C
  one_mul := semidirectOne_mul C
  mul_one := semidirectMul_one C
  inv_mul_cancel := semidirectInv_mul_self C

@[simp]
theorem semidirect_mul_eq [AdditiveGroupClosure C]
    (a b : SemidirectElement C) :
    a * b = semidirectMul C a b := rfl

@[simp]
theorem semidirect_one_eq [AdditiveGroupClosure C] :
    (1 : SemidirectElement C) = semidirectOne C := rfl

@[simp]
theorem semidirect_inv_eq [AdditiveGroupClosure C]
    (a : SemidirectElement C) :
    a⁻¹ = semidirectInv C a := rfl

end FunctionCode

end FiniteDifference

end

end Grassmann.Affine
