import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Prod
import Grassmann.BilinearForms.Basic

/-!
# Left-right orbits of finite-dimensional linear maps

Two linear maps between the same finite-dimensional vector spaces have the same rank
exactly when invertible changes of coordinates on their source and target intertwine
them.  This is the linear-map normal form used to prove that the eigenvalues of the
bilinear-forms association scheme depend only on the rank of the Fourier frequency.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Linear maps with ranges of the same dimension are intertwined by automorphisms of
their common domain and codomain. -/
theorem exists_linearEquiv_comp_eq_comp_of_finrank_range_eq
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (f g : V →ₗ[K] W)
    (hrange : Module.finrank K (LinearMap.range f) =
      Module.finrank K (LinearMap.range g)) :
    ∃ eV : V ≃ₗ[K] V, ∃ eW : W ≃ₗ[K] W,
      g.comp eV.toLinearMap = eW.toLinearMap.comp f := by
  classical
  obtain ⟨Cf, hCf'⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨Cg, hCg'⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  have hCf : IsCompl Cf (LinearMap.ker f) := hCf'.symm
  have hCg : IsCompl Cg (LinearMap.ker g) := hCg'.symm
  let ef : Cf ≃ₗ[K] LinearMap.range f := f.kerComplementEquivRange hCf
  let eg : Cg ≃ₗ[K] LinearMap.range g := g.kerComplementEquivRange hCg
  let eRange : LinearMap.range f ≃ₗ[K] LinearMap.range g :=
    LinearEquiv.ofFinrankEq _ _ hrange
  let eComp : Cf ≃ₗ[K] Cg := ef.trans (eRange.trans eg.symm)
  have hker : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (LinearMap.ker g) := by
    have hf := LinearMap.finrank_range_add_finrank_ker f
    have hg := LinearMap.finrank_range_add_finrank_ker g
    omega
  let eKer : LinearMap.ker f ≃ₗ[K] LinearMap.ker g :=
    LinearEquiv.ofFinrankEq _ _ hker
  let decompF : (Cf × LinearMap.ker f) ≃ₗ[K] V :=
    Cf.prodEquivOfIsCompl (LinearMap.ker f) hCf
  let decompG : (Cg × LinearMap.ker g) ≃ₗ[K] V :=
    Cg.prodEquivOfIsCompl (LinearMap.ker g) hCg
  let eV : V ≃ₗ[K] V :=
    decompF.symm.trans ((LinearEquiv.prodCongr eComp eKer).trans decompG)
  obtain ⟨eW, heW⟩ := Submodule.exists_linearEquiv_restrict_eq eRange
  refine ⟨eV, eW, ?_⟩
  ext x
  let parts := decompF.symm x
  have hx : x = decompF parts := (decompF.apply_symm_apply x).symm
  rw [hx]
  simp only [LinearMap.comp_apply]
  change g (eV (decompF parts)) = eW (f (decompF parts))
  rw [show eV (decompF parts) = decompG (eComp parts.1, eKer parts.2) by
    simp [eV]]
  change g ((eComp parts.1 : Cg) + (eKer parts.2 : LinearMap.ker g)) =
    eW (f ((parts.1 : Cf) + (parts.2 : LinearMap.ker f)))
  rw [map_add, map_add, (eKer parts.2).property, parts.2.property]
  simp
  change (g (eComp parts.1) : W) = eW (f parts.1)
  have heComp : (g (eComp parts.1) : W) =
      (eRange (ef parts.1) : LinearMap.range g) := by
    change (g (eg.symm (eRange (ef parts.1))) : W) =
      (eRange (ef parts.1) : LinearMap.range g)
    have h := congrArg Subtype.val (eg.apply_symm_apply (eRange (ef parts.1)))
    exact h
  rw [heComp]
  change ((eRange (ef parts.1) : LinearMap.range g) : W) = eW (f parts.1)
  rw [heW (ef parts.1)]
  rfl

/-- Simultaneous invertible changes of coordinates on the source and target act
linearly and invertibly on a space of linear maps. -/
def linearMapLeftRightEquiv
    {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W]
    (eV : V ≃ₗ[K] V) (eW : W ≃ₗ[K] W) :
    (V →ₗ[K] W) ≃ₗ[K] (V →ₗ[K] W) where
  toFun f := eW.toLinearMap.comp (f.comp eV.symm.toLinearMap)
  invFun f := eW.symm.toLinearMap.comp (f.comp eV.toLinearMap)
  left_inv f := by
    ext x
    simp
  right_inv f := by
    ext x
    simp
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp

@[simp] theorem linearMapLeftRightEquiv_apply
    {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W]
    (eV : V ≃ₗ[K] V) (eW : W ≃ₗ[K] W) (f : V →ₗ[K] W) (x : V) :
    linearMapLeftRightEquiv eV eW f x = eW (f (eV.symm x)) := by
  rfl

/-- The induced left-right action on rectangular matrices. -/
def matrixLeftRightEquiv {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2)) :
    MatrixSpace p q ≃ₗ[F2] MatrixSpace p q :=
  (Matrix.toLin' : MatrixSpace p q ≃ₗ[F2]
      ((Fin q → F2) →ₗ[F2] (Fin p → F2))).trans
    ((linearMapLeftRightEquiv eDom eCod).trans
      (LinearMap.toMatrix' :
        ((Fin q → F2) →ₗ[F2] (Fin p → F2)) ≃ₗ[F2] MatrixSpace p q))

@[simp] theorem matrixLeftRightEquiv_apply_mulVecLin {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2))
    (A : MatrixSpace p q) :
    (matrixLeftRightEquiv eDom eCod A).mulVecLin =
      eCod.toLinearMap.comp (A.mulVecLin.comp eDom.symm.toLinearMap) := by
  exact Matrix.toLin'_toMatrix' _

/-- Invertible left-right coordinate changes preserve matrix rank. -/
theorem rank_matrixLeftRightEquiv {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2))
    (A : MatrixSpace p q) :
    (matrixLeftRightEquiv eDom eCod A).rank = A.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    matrixLeftRightEquiv_apply_mulVecLin]
  have hright : LinearMap.range (A.mulVecLin.comp eDom.symm.toLinearMap) =
      LinearMap.range A.mulVecLin :=
    LinearMap.range_comp_of_range_eq_top A.mulVecLin eDom.symm.range
  change Module.finrank F2
      (LinearMap.range (eCod.toLinearMap.comp
        (A.mulVecLin.comp eDom.symm.toLinearMap))) =
    Module.finrank F2 (LinearMap.range A.mulVecLin)
  rw [LinearMap.range_comp, hright, LinearEquiv.finrank_map_eq]

/-- Matrices of equal rank lie in one left-right general-linear orbit. -/
theorem exists_matrixLeftRightEquiv_apply_eq_of_rank_eq
    {p q : ℕ} {A B : MatrixSpace p q} (hAB : A.rank = B.rank) :
    ∃ eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2),
      ∃ eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2),
        matrixLeftRightEquiv eDom eCod A = B := by
  have hrange : Module.finrank F2 (LinearMap.range A.mulVecLin) =
      Module.finrank F2 (LinearMap.range B.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]; exact hAB
  obtain ⟨eDom, eCod, hintertwine⟩ :=
    exists_linearEquiv_comp_eq_comp_of_finrank_range_eq
      A.mulVecLin B.mulVecLin hrange
  refine ⟨eDom, eCod, ?_⟩
  have hmaps : (matrixLeftRightEquiv eDom eCod A).mulVecLin = B.mulVecLin := by
    rw [matrixLeftRightEquiv_apply_mulVecLin]
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hintertwine (eDom.symm x)
    simp at hx
    exact hx.symm
  exact (Matrix.toLin' : MatrixSpace p q ≃ₗ[F2]
    ((Fin q → F2) →ₗ[F2] (Fin p → F2))).injective hmaps

end
end Grassmann.BilinearForms
