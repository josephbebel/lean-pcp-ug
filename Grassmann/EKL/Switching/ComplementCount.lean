import ForMathlib.LinearAlgebra.ComplementCount
import Grassmann.EKL.Switching.Derivatives

/-!
# Exact counts for the two switching index sets

The first index chooses a complement inside the larger image subspace.
The second chooses a complement in the quotient by the smaller domain
subspace.
-/

namespace Grassmann.EKL

noncomputable section

open Submodule

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The first switching index is a complement of the smaller subspace in the larger one. -/
def switchingVIndexEquivComplements
    {V₁ V₂ : Submodule K V} (hV : V₁ ≤ V₂) :
    switchingVIndex V₁ V₂ ≃
      {T : Submodule K V₂ // IsCompl (V₁.comap V₂.subtype) T} := by
  let e := V₂.mapIic
  let p : Set.Iic V₂ := ⟨V₁, hV⟩
  have hP : e.symm p = V₁.comap V₂.subtype := rfl
  have hcompl (U : Set.Iic V₂) : IsCompl p U ↔ U.1 ⊔ V₁ = V₂ ∧ U.1 ⊓ V₁ = ⊥ := by
    rw [Set.Iic.isCompl_iff]
    change Disjoint V₁ U.1 ∧ V₁ ⊔ U.1 = V₂ ↔ _
    rw [disjoint_iff, sup_comm V₁, inf_comm V₁, and_comm]
  refine
    { toFun := fun U => ⟨e.symm ⟨U.1, U.2.1⟩, ?_⟩
      invFun := fun T => ⟨(e T.1).1, (e T.1).2, ?_⟩
      left_inv := fun U => Subtype.ext (congrArg (fun T : Set.Iic V₂ => T.1)
        (e.apply_symm_apply ⟨U.1, U.2.1⟩))
      right_inv := fun T => Subtype.ext (e.symm_apply_apply T.1) }
  · rw [← hP]
    exact e.symm.isCompl_iff.mp ((hcompl ⟨U.1, U.2.1⟩).mpr U.2.2)
  · apply (hcompl (e T.1)).mp
    have hT : IsCompl (e.symm p) T.1 := by rw [hP]; exact T.2
    simpa only [OrderIso.apply_symm_apply] using e.isCompl_iff.mp hT

/-- The second switching index is a complement after quotienting out the smaller subspace. -/
def switchingWIndexEquivComplements
    {W₁ W₂ : Submodule K W} (hW : W₂ ≤ W₁) :
    switchingWIndex W₁ W₂ ≃
      {T : Submodule K (W ⧸ W₂) // IsCompl (W₁.map W₂.mkQ) T} := by
  let e := W₂.comapMkQRelIso
  let p : Set.Ici W₂ := ⟨W₁, hW⟩
  have hP : e.symm p = W₁.map W₂.mkQ := rfl
  have hcompl (U : Set.Ici W₂) : IsCompl p U ↔ U.1 ⊔ W₁ = ⊤ ∧ U.1 ⊓ W₁ = W₂ := by
    rw [Set.Ici.isCompl_iff]
    change Codisjoint W₁ U.1 ∧ W₁ ⊓ U.1 = W₂ ↔ _
    rw [codisjoint_iff, sup_comm W₁, inf_comm W₁]
  refine
    { toFun := fun U => ⟨e.symm ⟨U.1, U.2.1⟩, ?_⟩
      invFun := fun T => ⟨(e T.1).1, (e T.1).2, ?_⟩
      left_inv := fun U => Subtype.ext (congrArg (fun T : Set.Ici W₂ => T.1)
        (e.apply_symm_apply ⟨U.1, U.2.1⟩))
      right_inv := fun T => Subtype.ext (e.symm_apply_apply T.1) }
  · rw [← hP]
    exact e.symm.isCompl_iff.mp ((hcompl ⟨U.1, U.2.1⟩).mpr U.2.2)
  · apply (hcompl (e T.1)).mp
    have hT : IsCompl (e.symm p) T.1 := by rw [hP]; exact T.2
    simpa only [OrderIso.apply_symm_apply] using e.isCompl_iff.mp hT

theorem natCard_switchingVIndex [Module.Finite K V]
    {V₁ V₂ : Submodule K V} (hV : V₁ ≤ V₂) :
    Nat.card (switchingVIndex V₁ V₂) =
      Nat.card K ^ ((Module.finrank K V₂ - Module.finrank K V₁) * Module.finrank K V₁) := by
  rw [Nat.card_congr (switchingVIndexEquivComplements hV), ForMathlib.natCard_complements,
    (Submodule.comapSubtypeEquivOfLe hV).finrank_eq]

theorem natCard_switchingWIndex [Module.Finite K W]
    {W₁ W₂ : Submodule K W} (hW : W₂ ≤ W₁) :
    Nat.card (switchingWIndex W₁ W₂) =
      Nat.card K ^ ((Module.finrank K W - Module.finrank K W₁) *
        (Module.finrank K W₁ - Module.finrank K W₂)) := by
  rw [Nat.card_congr (switchingWIndexEquivComplements hW), ForMathlib.natCard_complements]
  have hdim := LinearMap.finrank_range_add_finrank_ker (W₂.mkQ.comp W₁.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe hW).finrank_eq] at hdim
  have hquot := Submodule.finrank_quotient_add_finrank W₂
  congr 2 <;> omega

/-- If the smaller image and kernel come from a rank-`k` map, the joint
number of switching choices is `q ^ (k * (dim V₂ + codim W₂ - 2 * k))`. -/
theorem natCard_switchingIndices [Module.Finite K V] [Module.Finite K W]
    {V₁ V₂ : Submodule K V} {W₁ W₂ : Submodule K W}
    (X : W →ₗ[K] V) (k : ℕ)
    (hXr : X.range = V₁) (hXk : X.ker = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁) (hk : Module.finrank K V₁ = k) :
    Nat.card (switchingVIndex V₁ V₂ × switchingWIndex W₁ W₂) =
      Nat.card K ^ (k * (Module.finrank K V₂ +
        (Module.finrank K W - Module.finrank K W₂) - 2 * k)) := by
  have hdim := X.finrank_range_add_finrank_ker
  rw [hXr, hXk, hk] at hdim
  have hVdim := Submodule.finrank_mono hV
  have hWdim := Submodule.finrank_mono hW
  have hcodim : Module.finrank K W - Module.finrank K W₁ = k := by omega
  rw [Nat.card_prod, natCard_switchingVIndex hV, natCard_switchingWIndex hW,
    hk, hcodim, ← pow_add, Nat.mul_comm (Module.finrank K V₂ - k) k, ← Nat.mul_add]
  congr 2
  omega

end

end Grassmann.EKL
