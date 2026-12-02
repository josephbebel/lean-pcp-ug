import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Positive bounded linear functionals on `C₀(X,ℝ)`

The definition `IsPositiveCLM` and its basic lemmas, shared by the signed Riesz–Markov–Kakutani
development and the order-dual Jordan decomposition.
-/

open scoped ZeroAtInfty CompactlySupported

namespace ForMathlib

noncomputable section

namespace SignedRMK

variable {X : Type*} [TopologicalSpace X]

local instance instSubC0PositiveCLM : Sub (C₀(X, ℝ)) := ZeroAtInftyContinuousMap.instSub
local instance instAddGroupC0PositiveCLM : AddGroup (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instAddGroup

/-- A (bounded) linear functional on `C₀(X,ℝ)` is **positive** if it maps pointwise-nonnegative
functions to nonnegative reals. -/
def IsPositiveCLM (Λ : C₀(X, ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ Λ f

lemma IsPositiveCLM.apply_le_apply_of_le {Λ : C₀(X, ℝ) →L[ℝ] ℝ} (hΛ : IsPositiveCLM (X := X) Λ)
    {f g : C₀(X, ℝ)} (hfg : ∀ x, f x ≤ g x) :
    Λ f ≤ Λ g := by
  have hnonneg : 0 ≤ Λ (g - f) :=
    hΛ (g - f) (by
      intro x
      exact sub_nonneg.mpr (hfg x))
  have : 0 ≤ Λ g - Λ f := by
    simpa [ContinuousLinearMap.map_sub] using hnonneg
  exact sub_nonneg.mp this

lemma IsPositiveCLM.smul {Λ : C₀(X, ℝ) →L[ℝ] ℝ} (hΛ : IsPositiveCLM (X := X) Λ) {c : ℝ}
    (hc : 0 ≤ c) :
    IsPositiveCLM (X := X) (c • Λ) := by
  intro f hf
  simpa [smul_apply, smul_eq_mul] using mul_nonneg hc (hΛ f hf)

lemma IsPositiveCLM.add {Λ₁ Λ₂ : C₀(X, ℝ) →L[ℝ] ℝ}
    (h₁ : IsPositiveCLM (X := X) Λ₁) (h₂ : IsPositiveCLM (X := X) Λ₂) :
    IsPositiveCLM (X := X) (Λ₁ + Λ₂) := by
  intro f hf
  simpa [add_apply] using add_nonneg (h₁ f hf) (h₂ f hf)

end SignedRMK

end
