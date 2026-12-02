import Grassmann.Affine.Flat.Carrier
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality of linear flats

Annihilators give an inclusion-reversing equivalence between flats of
complementary dimensions. The inverse is the coannihilator in the original
ambient space.
-/

namespace Grassmann.Affine.LinFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The dual annihilator identifies flats of complementary dimensions. -/
noncomputable def dualEquiv {k l : ℕ} (hkl : k + l = Module.finrank K V) :
    LinFlat K V k ≃ LinFlat K (Module.Dual K V) l where
  toFun S :=
    { carrier := S.carrier.dualAnnihilator
      finrank_eq := by
        have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S.carrier
        rw [S.finrank_eq, ← hkl] at h
        omega }
  invFun T :=
    { carrier := T.carrier.dualCoannihilator
      finrank_eq := by
        have h := Subspace.finrank_add_finrank_dualCoannihilator_eq T.carrier
        rw [T.finrank_eq, ← hkl] at h
        omega }
  left_inv S := LinFlat.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv T := LinFlat.ext Subspace.dualCoannihilator_dualAnnihilator_eq

@[simp] lemma dualEquiv_carrier {k l : ℕ} (hkl : k + l = Module.finrank K V)
    (S : LinFlat K V k) : (dualEquiv hkl S).carrier = S.carrier.dualAnnihilator := rfl

@[simp] lemma dualEquiv_symm_carrier {k l : ℕ} (hkl : k + l = Module.finrank K V)
    (T : LinFlat K (Module.Dual K V) l) :
    ((dualEquiv hkl).symm T).carrier = T.carrier.dualCoannihilator := rfl

/-- Incidence on either side of the dual pairing is the same condition. -/
lemma carrier_le_dualEquiv_iff {i k l : ℕ} (hkl : k + l = Module.finrank K V)
    (R : LinFlat K (Module.Dual K V) i) (S : LinFlat K V k) :
    R.carrier ≤ (dualEquiv hkl S).carrier ↔ S.carrier ≤ R.carrier.dualCoannihilator := by
  constructor
  · intro h
    have hh := Submodule.dualCoannihilator_anti h
    rwa [dualEquiv_carrier, Subspace.dualAnnihilator_dualCoannihilator_eq] at hh
  · intro h
    have hh := Submodule.dualAnnihilator_anti h
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hh

/-- Inclusion of dual flats reverses inclusion of their original flats. -/
lemma dualEquiv_carrier_le_dualEquiv_iff {i j k l : ℕ}
    (hij : i + j = Module.finrank K V) (hkl : k + l = Module.finrank K V)
    (S : LinFlat K V i) (T : LinFlat K V k) :
    (dualEquiv hkl T).carrier ≤ (dualEquiv hij S).carrier ↔ S.carrier ≤ T.carrier := by
  rw [carrier_le_dualEquiv_iff, dualEquiv_carrier, Subspace.dualAnnihilator_dualCoannihilator_eq]

end Grassmann.Affine.LinFlat
