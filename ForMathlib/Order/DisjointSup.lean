import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Hom.Basic

/-! # Adding a prescribed part disjoint from the forbidden part -/

/-- Adjoining a fixed element sends the elements disjoint from both the prescribed
and forbidden parts to those that contain the prescribed part and avoid the
forbidden part. Relative complement removes the prescribed part. -/
def disjointSupOrderIso {α : Type*} [GeneralizedBooleanAlgebra α] {D E : α}
    (hDE : Disjoint D E) :
    {R : α // Disjoint (D ⊔ E) R} ≃o {S : α // Disjoint D S ∧ E ≤ S} where
  toFun R :=
    ⟨R.1 ⊔ E, (disjoint_sup_right.mpr ⟨R.2.mono_left le_sup_left, hDE⟩),
      le_sup_right⟩
  invFun S :=
    ⟨S.1 \ E, disjoint_sup_left.mpr
      ⟨S.2.1.mono_right sdiff_le, disjoint_sdiff_self_right⟩⟩
  left_inv R := Subtype.ext <|
    (R.2.mono_left le_sup_right).sdiff_eq_of_sup_eq (sup_comm E R.1)
  right_inv S := Subtype.ext <| (sup_comm _ _).trans (sup_sdiff_cancel_right S.2.2)
  map_rel_iff' := by
    intro R R'
    change R.1 ⊔ E ≤ R'.1 ⊔ E ↔ R.1 ≤ R'.1
    refine ⟨fun h => ?_, fun h => sup_le_sup_right h E⟩
    have hc : (R.1 ⊔ E) \ E = R.1 :=
      (R.2.mono_left le_sup_right).sdiff_eq_of_sup_eq (sup_comm E R.1)
    have hc' : (R'.1 ⊔ E) \ E = R'.1 :=
      (R'.2.mono_left le_sup_right).sdiff_eq_of_sup_eq (sup_comm E R'.1)
    rw [← hc, ← hc']
    exact sdiff_le_sdiff_right h

/-- The forward map adjoins the prescribed part. -/
@[simp] theorem disjointSupOrderIso_apply_val {α : Type*} [GeneralizedBooleanAlgebra α]
    {D E : α} (hDE : Disjoint D E) (R : {R : α // Disjoint (D ⊔ E) R}) :
    (disjointSupOrderIso hDE R).1 = R.1 ⊔ E := rfl

/-- The inverse removes the prescribed part. -/
@[simp] theorem disjointSupOrderIso_symm_apply_val {α : Type*} [GeneralizedBooleanAlgebra α]
    {D E : α} (hDE : Disjoint D E) (S : {S : α // Disjoint D S ∧ E ≤ S}) :
    ((disjointSupOrderIso hDE).symm S).1 = S.1 \ E := rfl
