import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-!
# Differentiability and `fderiv` of affine maps

Standard facts about the affine map `ψ(x) = ρ • x + c` on `Fin n → ℝ`, its pointwise form
`x ↦ (fun j => ρ * x j + c j)`, and the pair map `x ↦ (x, ρ • x + c)`, used to differentiate
`F(x, ρx + σz)` in the bivariate integration by parts for Borell's inequality.
-/

/-- The affine map x ↦ ρ • x + c is differentiable. -/
lemma differentiable_smul_add_const (ρ : ℝ) (c : Fin n → ℝ) :
    Differentiable ℝ (fun x : Fin n → ℝ => ρ • x + c) := by
  intro x
  exact DifferentiableAt.add (DifferentiableAt.const_smul differentiableAt_id ρ)
    (differentiableAt_const _)

/-- The affine map x ↦ (fun j => ρ * x j + c j) is differentiable.
    This is the pointwise version of `differentiable_smul_add_const`. -/
lemma differentiable_pointwise_affine (ρ : ℝ) (c : Fin n → ℝ) :
    Differentiable ℝ (fun x : Fin n → ℝ => fun j => ρ * x j + c j) := by
  have heq : (fun x : Fin n → ℝ => fun j => ρ * x j + c j) =
             (fun x : Fin n → ℝ => ρ • x + c) := by
    ext x j; rfl
  rw [heq]
  exact differentiable_smul_add_const ρ c

/-- The fderiv of the affine map x ↦ ρ • x + c equals ρ • id. -/
lemma fderiv_smul_add_const (ρ : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ (fun x' : Fin n → ℝ => ρ • x' + c) x =
    ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have h : HasFDerivAt (fun x' : Fin n → ℝ => ρ • x' + c)
                       (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := by
    have h1 : HasFDerivAt (fun x' : Fin n → ℝ => ρ • x')
                          (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
      HasFDerivAt.const_smul (hasFDerivAt_id x) ρ
    have h2 : HasFDerivAt (fun _ : Fin n → ℝ => c)
                          (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x :=
      hasFDerivAt_const c x
    simpa using HasFDerivAt.add h1 h2
  exact h.fderiv

/-- The fderiv of the pointwise affine map x ↦ (fun j => ρ * x j + c j) equals ρ • id. -/
lemma fderiv_pointwise_affine (ρ : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ (fun x' : Fin n → ℝ => fun j => ρ * x' j + c j) x =
    ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have heq : (fun x' : Fin n → ℝ => fun j => ρ * x' j + c j) =
             (fun x' : Fin n → ℝ => ρ • x' + c) := by
    ext x' j; rfl
  rw [heq]
  exact fderiv_smul_add_const ρ c x

/-- The pair (id, affine) is differentiable: x ↦ (x, ρ • x + c). -/
lemma differentiable_prodMk_id_affine (ρ : ℝ) (c : Fin n → ℝ) :
    Differentiable ℝ (fun x : Fin n → ℝ => (x, ρ • x + c)) :=
  Differentiable.prodMk differentiable_id (differentiable_smul_add_const ρ c)

/-- The fderiv of the pair map `x ↦ (x, ρ • x + c)` is `id.prod (ρ • id)`. -/
lemma fderiv_prodMk_id_affine (ρ : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ (fun x' : Fin n → ℝ => (x', ρ • x' + c)) x =
    (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod
    (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
  have h1 : HasFDerivAt (fun x' : Fin n → ℝ => x')
                        (ContinuousLinearMap.id ℝ _) x := hasFDerivAt_id x
  have h2 : HasFDerivAt (fun x' : Fin n → ℝ => ρ • x' + c)
                        (ρ • ContinuousLinearMap.id ℝ _) x := by
    rw [← fderiv_smul_add_const ρ c x]
    exact (differentiable_smul_add_const ρ c x).hasFDerivAt
  exact (h1.prodMk h2).fderiv

end Gaussian
