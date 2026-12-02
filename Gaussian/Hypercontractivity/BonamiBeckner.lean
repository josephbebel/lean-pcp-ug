import Gaussian.Hermite.LowDegree.Bounds
import Gaussian.Hermite.LowDegree.Projection
import Gaussian.Hypercontractivity.BonamiBecknerTruncation

/-!
# Gaussian hypercontractivity (Bonami–Beckner), dual form

The Gaussian hypercontractive inequality, in the `(1+ρ², 2)` ("dual") form

`‖U_ρ f‖₂ ≤ ‖f‖_{1+ρ²}`,   `0 ≤ ρ ≤ 1`,

which is the Gaussian analogue of the Boolean statement `Boolean.Cube.bonami_beckner`.

## Why this form

Two equivalent forms of Gaussian hypercontractivity are in common use:

* the **primal** `(2, q)` form `‖U_ρ f‖_q ≤ ‖f‖₂` for `ρ ≤ (q-1)^{-1/2}`;
* the **dual** `(1+ρ², 2)` form `‖U_ρ f‖₂ ≤ ‖f‖_{1+ρ²}`.

They are Hölder-adjoint to each other (this is how `Boolean.Cube.bonami_beckner` is obtained from
`Boolean.Cube.cubeSemigroup_hypercontractive` in the Boolean development). The dual form fits the
Gaussian Hermite material of this library, because `‖U_ρ f‖₂²` is expressed as a
correlated expectation: `Gaussian.Hermite.correlatedParseval` gives

`𝔼_{(X,Y) ρ²-correlated}[f(X) f(Y)] = ∑_α ρ^{2|α|} f̂(α)² = ‖U_ρ f‖₂²`,

and `Gaussian.Hermite.rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation` converts that into
a bound on low-degree Hermite mass. Writing `s = ρ²` throughout keeps everything inside the
`gaussianExpectation` API and avoids introducing `√s`.

## Integrability

`gaussianExpectation` is a Bochner integral, so it returns `0` for a non-integrable integrand.
The `MemLp f 2` hypothesis rules that out: on a probability measure `MemLp f 2` gives
`Integrable (f ⊗ f)` under the correlated law by Cauchy–Schwarz, and `1 + s ≤ 2` gives
`Integrable (|f|^{1+s})`, so both sides are finite integrals of integrable functions. Sanity
checks: at `s = 1` both sides are `∫ f²` (equality); as `s → 0` the statement degenerates to
Jensen `(𝔼 f)² ≤ ‖f‖₁²`; at `f = 0` both sides vanish.

## Proof and parameter range

The theorem covers `0 < s < 1` and every `MemLp f 2 γⁿ`. Its proof has two parts:

* `Gaussian.Hypercontractivity.gaussian_bonami_beckner_of_bdd` — the **bounded measurable** case,
  for every `s ∈ (0,1)`. This is Gross's log-Sobolev argument: the primal bound
  `‖P_T f‖_{q(T)} ≤ ‖f‖₂`, `q(T) = 1 + e^{2T}`, at an arbitrary time `T > 0`
  (`Gaussian.Hypercontractivity.OU.GeneralTime`), turned into the dual form by self-adjointness
  of `U_ρ` plus Hölder (`Gaussian.Hypercontractivity.OU.DualGeneral`), with `s = e^{-2T}`.
* `Gaussian.Hypercontractivity.gaussian_bonami_beckner_of_memLp`
  (`Gaussian.Hypercontractivity.BonamiBecknerTruncation`) — the truncation and limiting step
  removing boundedness: `L²`-continuity of the correlated bilinear form (it is the diagonal of
  `⟪·,·⟫` composed with two measure-preserving `L²` isometries) plus dominated convergence on the
  `L^{1+s}` side.

The domination estimates in Gross's differential inequality depend on the finite right endpoint
`T` only through `gaussianGrossQ T`, so they hold for every `T > 0`, with no restriction
`q ≤ 3` or `s ≥ 1/2`; the case `T = log √2` is a special case. The dual inequality is used by
`UniqueGames.EldanMoshkovitz.gaussian_level_d_inequality` and
`UniqueGames.EldanMoshkovitz.lowDegreeConsistency`.
-/

namespace Gaussian
namespace Hypercontractivity

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

variable {n : ℕ}

/-! ## The main theorem -/

/-- **Gaussian hypercontractivity (Bonami–Beckner–Nelson), dual form.**

With `s = ρ²`, this says `‖U_ρ f‖₂² ≤ ‖f‖_{1+ρ²}²`, the left-hand side written as the
`s`-correlated expectation `𝔼[f(X) f(Y)]`. It holds for the whole range `0 < s < 1`; see the
module docstring. The Boolean analogue is `Boolean.Cube.bonami_beckner`.

This restates `gaussian_bonami_beckner_of_memLp` under the name used by the level-`d`
inequalities and by `UniqueGames.EldanMoshkovitz`. -/
theorem gaussian_bonami_beckner (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    Gaussian.gaussianExpectation s (fun x y => f x * f y)
      ≤ (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s)) :=
  gaussian_bonami_beckner_of_memLp s hs0 hs1 f hf

/-! ## Consequence: low-degree Hermite mass of a general `L²` function -/

/-- Low-degree Hermite mass is controlled by the `L^{1+s}` norm, for `0 < s < 1`.

This is the Gaussian analogue of `Boolean.Cube.indicator_trunc_from_bonami_beckner`. It combines
the theorem above with the monotonicity
`Gaussian.Hermite.rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation`. -/
theorem lowDegreeCoeffMass_le_of_lt_one (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (d : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    s ^ d * lowDegreeCoeffMass (n := n) d f
      ≤ (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s)) :=
  le_trans
    (rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation (n := n) s ⟨hs0, hs1⟩ d f hf)
    (gaussian_bonami_beckner (n := n) s hs0 hs1 f hf)

/-- The boundary case `s = 1` of `lowDegreeCoeffMass_le_of_lt_one`.

At `s = 1` the hypercontractive inequality degenerates to an equality and the bound is just
Parseval/Bessel, so no hypercontractivity is needed. This case is reached: the level-`d`
optimizer `s = d/(2 log(1/α))` equals `1` when `d = 2 log(1/α)`, which the level-`d` hypothesis
`d ≤ 2 log(1/α)` permits. -/
theorem lowDegreeCoeffMass_le_one (d : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    (1 : ℝ) ^ d * lowDegreeCoeffMass (n := n) d f
      ≤ (∫ x, |f x| ^ (1 + (1 : ℝ)) ∂(_root_.gaussianPi n)) ^ (2 / (1 + (1 : ℝ))) := by
  have hmass :=
    rho_pow_mul_lowDegreeCoeffMass_le_tsum (n := n) (ρ := 1) zero_le_one le_rfl d f hf
  have htsum :
      (∑' α : Fin n → ℕ,
          ((1 : ℝ) ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2)
        = ∫ x, (f x) ^ 2 ∂(_root_.gaussianPi n) := by
    rw [← hermiteCoeff_parseval (n := n) f hf]
    exact tsum_congr (fun α => by rw [one_pow, one_mul])
  rw [htsum] at hmass
  -- Rewrite the right-hand side: `(∫ |f|^2)^(2/2) = ∫ f^2`.
  have hrhs :
      (∫ x, |f x| ^ (1 + (1 : ℝ)) ∂(_root_.gaussianPi n)) ^ (2 / (1 + (1 : ℝ)))
        = ∫ x, (f x) ^ 2 ∂(_root_.gaussianPi n) := by
    have hpt : ∀ x : Fin n → ℝ, |f x| ^ (1 + (1 : ℝ)) = (f x) ^ 2 := by
      intro x
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp only [hpt]
    norm_num
  rw [hrhs]
  exact hmass

/-- Low-degree Hermite mass bound for the whole range `0 < s ≤ 1` of the noise parameter. -/
theorem lowDegreeCoeffMass_le (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (d : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    s ^ d * lowDegreeCoeffMass (n := n) d f
      ≤ (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s)) := by
  rcases hs1.lt_or_eq with h | h
  · exact lowDegreeCoeffMass_le_of_lt_one (n := n) s hs0 h d f hf
  · subst h
    exact lowDegreeCoeffMass_le_one (n := n) d f hf

end

end Hypercontractivity
end Gaussian
