import UniqueGames.GrassmannAgreement.Concrete.Basic
import UniqueGames.GrassmannAgreement.Plane.DecodeEvalF2
import UniqueGames.AffinePatch.LinearF2
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual image of binary quotient patches

This file converts a binary affine quotient observation `(P, a)` into the Grassmann functional on
the dual image of the linear part of `P`, and proves the exact shift-corrected evaluation
equivalence.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_quotientPatchDual : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_quotientPatchDual : NeZero 2 :=
  ⟨by decide⟩

-- The linear dual's module structure comes from pointwise scalar action.  Give
-- it the additive group induced by that module before using it as a Grassmann
-- ambient, so its group and module structures are coherent.
abbrev instAddCommGroupAffineDualF2 (m : ℕ) :
    AddCommGroup (Module.Dual F2 (AffineLabelSpace 2 m)) :=
  LinearMap.addCommGroup

section
open UniqueGames.QuotientPatch

/-- The dual image of the linear part of a binary quotient patch. -/
def _root_.UniqueGames.QuotientPatch.dualImageF2 {m r : ℕ} (P : QuotientPatch 2 m r) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) r where
  carrier := LinearMap.range P.linearPartF2.dualMap
  finrank_eq := by
    calc
      Module.finrank F2 (LinearMap.range P.linearPartF2.dualMap)
          = Module.finrank F2 (LinearMap.range P.linearPartF2) := by
            exact LinearMap.finrank_range_dualMap_eq_finrank_range P.linearPartF2
      _ = Module.finrank F2 (SmallLabelSpace 2 r) := by
            have hrange : LinearMap.range P.linearPartF2 = ⊤ :=
              LinearMap.range_eq_top.mpr P.linearPartF2_surjective
            rw [hrange, finrank_top]
      _ = r := by
            simp [SmallLabelSpace, F2]

theorem _root_.UniqueGames.QuotientPatch.mem_dualImageF2_dualMap {m r : ℕ}
    (P : QuotientPatch 2 m r)
    (ψ : Module.Dual F2 (SmallLabelSpace 2 r)) :
    P.linearPartF2.dualMap ψ ∈ (P.dualImageF2 : Submodule F2
      (Module.Dual F2 (AffineLabelSpace 2 m))) :=
  LinearMap.mem_range_self P.linearPartF2.dualMap ψ

/-- Evaluation at a small label, as a functional on the small dual space. -/
def _root_.UniqueGames.QuotientPatch.smallDualEvalF2 {r : ℕ} (a : SmallLabelSpace 2 r) :
    Module.Dual F2 (SmallLabelSpace 2 r) →ₗ[F2] F2 where
  toFun ψ := ψ a
  map_add' ψ φ := by simp
  map_smul' c ψ := by simp

@[simp]
theorem _root_.UniqueGames.QuotientPatch.smallDualEvalF2_apply {r : ℕ}
    (a : SmallLabelSpace 2 r) (ψ : Module.Dual F2 (SmallLabelSpace 2 r)) :
    smallDualEvalF2 a ψ = ψ a := rfl

/--
The local Grassmann functional represented by quotient observation `(P, a)`.
It sends `P.linearPartF2.dualMap ψ` to `ψ (a - P.shift)`.
-/
def _root_.UniqueGames.QuotientPatch.observationFunctionalF2 {m r : ℕ}
    (P : QuotientPatch 2 m r) (a : SmallLabelSpace 2 r) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) P.dualImageF2 :=
  (smallDualEvalF2 (a - P.data.shift)).comp
    (LinearEquiv.ofInjective P.linearPartF2.dualMap
      (LinearMap.dualMap_injective_of_surjective P.linearPartF2_surjective)).symm.toLinearMap

theorem _root_.UniqueGames.QuotientPatch.observationFunctionalF2_apply_dualMap {m r : ℕ}
    (P : QuotientPatch 2 m r) (a : SmallLabelSpace 2 r)
    (ψ : Module.Dual F2 (SmallLabelSpace 2 r)) :
    P.observationFunctionalF2 a
        ⟨P.linearPartF2.dualMap ψ, P.mem_dualImageF2_dualMap ψ⟩ =
      ψ (a - P.data.shift) := by
  let e := LinearEquiv.ofInjective P.linearPartF2.dualMap
    (LinearMap.dualMap_injective_of_surjective P.linearPartF2_surjective)
  have he : e.symm ⟨P.linearPartF2.dualMap ψ, P.mem_dualImageF2_dualMap ψ⟩ = ψ := by
    exact e.symm_apply_apply ψ
  unfold observationFunctionalF2 smallDualEvalF2
  change (e.symm ⟨P.linearPartF2.dualMap ψ, P.mem_dualImageF2_dualMap ψ⟩)
      (a - P.data.shift) = ψ (a - P.data.shift)
  rw [he]

theorem _root_.UniqueGames.QuotientPatch.globalRestrict_dualEvalLinearF2_apply_dualMap {m r : ℕ}
    (P : QuotientPatch 2 m r) (lam : AffineLabelSpace 2 m)
    (ψ : Module.Dual F2 (SmallLabelSpace 2 r)) :
    GrassmannAgreement.GrassmannFunctional.globalRestrict
        (GrassmannAgreement.dualEvalLinearF2 lam) P.dualImageF2
        ⟨P.linearPartF2.dualMap ψ, P.mem_dualImageF2_dualMap ψ⟩ =
      ψ (P.linearPartF2 lam) := by
  simp [GrassmannAgreement.GrassmannFunctional.globalRestrict,
    GrassmannAgreement.dualEvalLinearF2, LinearMap.dualMap_apply]

/-- Coordinate evaluation on `SmallLabelSpace 2 r`, as a dual functional. -/
def _root_.UniqueGames.QuotientPatch.smallCoordDualF2 {r : ℕ} (j : Fin r) :
    Module.Dual F2 (SmallLabelSpace 2 r) where
  toFun x := x j
  map_add' x y := by simp
  map_smul' c x := by simp

@[simp]
theorem _root_.UniqueGames.QuotientPatch.smallCoordDualF2_apply {r : ℕ} (j : Fin r) (x : SmallLabelSpace 2 r) :
    smallCoordDualF2 j x = x j := rfl

theorem _root_.UniqueGames.QuotientPatch.smallLabel_eq_of_dual_apply_eq {r : ℕ}
    {x y : SmallLabelSpace 2 r}
    (h : ∀ ψ : Module.Dual F2 (SmallLabelSpace 2 r), ψ x = ψ y) :
    x = y := by
  ext j
  exact h (smallCoordDualF2 j)

/--
Exact quotient-observation conversion: a global label hits `(P, a)` iff the quotient observation
functional is the restriction of evaluation at that label to the patch dual image.
-/
theorem _root_.UniqueGames.QuotientPatch.eval_iff_observationFunctionalF2_eq_globalRestrict {m r : ℕ}
    (P : QuotientPatch 2 m r) (a : SmallLabelSpace 2 r)
    (lam : AffineLabelSpace 2 m) :
    P.eval lam = a ↔
      P.observationFunctionalF2 a =
        GrassmannAgreement.GrassmannFunctional.globalRestrict
          (GrassmannAgreement.dualEvalLinearF2 lam) P.dualImageF2 := by
  constructor
  · intro hhit
    have hlin : P.linearPartF2 lam = a - P.data.shift :=
      (P.eval_eq_iff_linearPartF2_eq_sub_shift lam a).1 hhit
    ext φ
    rcases φ.2 with ⟨ψ, hψ⟩
    have hφ :
        φ = ⟨P.linearPartF2.dualMap ψ, P.mem_dualImageF2_dualMap ψ⟩ := by
      apply Subtype.ext
      exact hψ.symm
    rw [hφ]
    rw [P.observationFunctionalF2_apply_dualMap,
      P.globalRestrict_dualEvalLinearF2_apply_dualMap, hlin]
  · intro hfun
    have hlin : P.linearPartF2 lam = a - P.data.shift := by
      apply smallLabel_eq_of_dual_apply_eq
      intro ψ
      have h :=
        LinearMap.congr_fun hfun
          ⟨P.linearPartF2.dualMap ψ, P.mem_dualImageF2_dualMap ψ⟩
      rw [P.observationFunctionalF2_apply_dualMap,
        P.globalRestrict_dualEvalLinearF2_apply_dualMap] at h
      exact h.symm
    exact (P.eval_eq_iff_linearPartF2_eq_sub_shift lam a).2 hlin

end

end

end UniqueGames.ConstantRegime
