import Gaussian.RobustBorell.Function.FiniteSlope
import Gaussian.RobustBorell.Function.ClosedModel

/-!
# Endpoint of the one-function robust Borell theorem

This module imports the one-function formalization of Theorem 1.5 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*.

Main theorem:

* `Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_borellTex`
  from `Gaussian.RobustBorell.Function.ClosedModel`: for `0 < ε < 1/4` there are `ρ0 < 1` and
  `C > 0` such that every measurable `f : ℝⁿ → [0,1]` with mean `1/2` and every
  `ρ ∈ (max ρ0 0, 1)` satisfy: `f` is within `C (δ(f,f)/√(1-ρ))^{1/4-ε}` in `L¹` of a function
  in the Gaussian `L¹`-closure of the models `x ↦ Φ(⟪a, x⟫)` (`IsBorellTexModel`), where
  `δ(f,f) = borellJ (1/2) (1/2) ρ - J_ρ(f, f)` is the deficit.

The closure is the right target family: when the deficit `δ` is zero, `f` can be a half-space
indicator, which is a limit of models `Φ(⟪a, x⟫)` but not one of them.

`Gaussian.RobustBorell.Function.FiniteSlope` contains the results for the models themselves:
the case of positive deficit, approximation in the zero-deficit case, and a counterexample
showing that the printed statement, with a model `Φ(⟪a, x⟫)` as target, fails when the deficit
is zero.
-/
