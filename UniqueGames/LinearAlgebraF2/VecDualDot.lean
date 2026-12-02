import UniqueGames.Walk.DictatorSubspaces

import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear functionals on `Vec n` are dot products

This file proves that every linear map `ℓ : (Fin n → F2) →ₗ[F2] F2` is of the form
`a ↦ dot a α` for some `α : Fin n → F2`, namely `α i = ℓ (e i)` (`exists_eq_dotLin`).

The proof expands in the coordinate basis directly and does not use `FiniteDimensional` or
`finrank`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

local notation "V" => Vec n

local instance instAddCommGroupV_VecDualDot : AddCommGroup V := by infer_instance
local instance instModuleV_VecDualDot : Module F2 V := by infer_instance

/-- The standard basis vector `e i`, with a `1` at coordinate `i` and `0` elsewhere. -/
def basisVec (i : Fin n) : V :=
  fun j : Fin n => if j = i then (1 : F2) else 0

@[simp] lemma basisVec_apply (i j : Fin n) :
    basisVec (n := n) i j = if j = i then (1 : F2) else 0 := rfl

lemma sum_smul_basisVec_eq (a : V) :
    (∑ i : Fin n, (a i) • basisVec (n := n) i) = a := by
  classical
  ext j
  -- Evaluate the `j`-th coordinate of the sum.
  simp [basisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The dot-product functional `a ↦ dot a α`. -/
noncomputable def dotLin (α : V) : V →ₗ[F2] F2 where
  toFun a := dot (ι := Fin n) a α
  map_add' a₁ a₂ := by
    classical
    unfold dot
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    classical
    unfold dot
    -- Scalar multiplication in `F2` is multiplication; pull `c` out of the sum.
    calc
      (∑ i : Fin n, (c • a) i * α i)
          =
        ∑ i : Fin n, c * (a i * α i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      _ =
        c * (∑ i : Fin n, a i * α i) := by
          simpa [mul_assoc] using
            (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n => a i * α i) (a := c)).symm

@[simp] lemma dotLin_apply (α a : V) :
    dotLin (n := n) α a = dot (ι := Fin n) a α := rfl

/-- Every linear functional on `Fin n → F2` is a dot product with some vector. -/
theorem exists_eq_dotLin (ℓ : V →ₗ[F2] F2) :
    ∃ α : V, ℓ = dotLin (n := n) α := by
  classical
  -- Define `α i := ℓ (e i)`.
  let α : V := fun i : Fin n => ℓ (basisVec (n := n) i)
  refine ⟨α, ?_⟩
  -- `LinearMap.ext` rather than `ext`, which would pick the Pi/basis extensionality lemma.
  apply LinearMap.ext
  intro a
  -- Expand `a` in the `basisVec` family.
  have ha : (∑ i : Fin n, (a i) • basisVec (n := n) i) = a :=
    sum_smul_basisVec_eq (n := n) a
  -- Push `ℓ` through the basis expansion of `a`.
  have : ℓ a = ℓ (∑ i : Fin n, (a i) • basisVec (n := n) i) := by
    simp [ha]
  calc
    ℓ a
        =
      ℓ (∑ i : Fin n, (a i) • basisVec (n := n) i) := this
    _ =
      ∑ i : Fin n, (a i) • ℓ (basisVec (n := n) i) := by
        simp
    _ =
      ∑ i : Fin n, a i * α i := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        simp [α, smul_eq_mul]
    _ = dot (ι := Fin n) a α := by
        simp [dot]
    _ = dotLin (n := n) α a := by
        rfl

end

end

end
end UniqueGames
