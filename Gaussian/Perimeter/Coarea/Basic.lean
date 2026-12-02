import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.DistributionalDerivative
import Gaussian.Perimeter.SuperlevelSets
import Gaussian.Perimeter.SmoothDuality
import Gaussian.Calculus.Gradient.Continuity
import Gaussian.Perimeter.Coarea.SmoothGrowth
import Gaussian.IBP.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Perimeter.Coarea.Superlevel
import Gaussian.Perimeter.SmoothStep
import Gaussian.Perimeter.Coarea.StrictStep
import Gaussian.BakryLedoux.ChainRule
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Gaussian.Perimeter.Coarea.IocLattice

/-!
# Gaussian coarea formula for smooth functions

This file proves the Gaussian coarea formula for `C¹`, `[0,1]`-valued functions `u` on `ℝⁿ`
(here `Fin n → ℝ`) whose gradient norm `|∇u|` is integrable against the standard Gaussian measure
`γ = gaussianPi n`:

`∫ t in (0,1], (gaussianPerimeter {x | u x ≥ t}).toReal dt = ∫ x, |∇u x|₂ dγ(x)`

(`gaussian_coarea_contDiff_Ioc`). The version over all levels `t ∈ ℝ`
(`gaussian_coarea_contDiff`) takes `Per_γ(univ) = 0` and integrability of the level-perimeter
function as hypotheses.

Most of the file works with the strict superlevel sets `superlevelSet u t = {u > t}`; the sets
`superlevelSetGE u t = {u ≥ t}` have the same perimeter for almost every `t`. The upper bound
`∫_{(0,1]} Per({u > t}) dt ≤ ∫ |∇u| dγ` is proved by approximating the indicator of `{u > t}` by
smooth steps `φ_k(u - t)`, bounding each level by a `liminf` of smoothed gradient integrals, and
applying Fatou's lemma and Tonelli's theorem. The perimeter `Per(A) = gaussianPerimeter A` is a
supremum of boundary functionals `BF(A, F) = ∫ 1_A div_γ F dγ` (`gaussianBoundaryFunctional`)
over test fields `F`; *dual near-attainment* refers to the statement that for
each `ε > 0` one test field `F` satisfies
`∫_{(0,1]} Per({u > t}) dt - ε ≤ |∫_{(0,1]} BF({u > t}, F) dt|`, which is equivalent to the upper
bound for smooth `u`. The structure `StrictCoareaIocInputs` (from
`Gaussian.Perimeter.Coarea.IocLattice`) collects measurability, the upper bound, and a.e.
finiteness and integrability of `t ↦ Per({u > t})`; the matching lower bound is derived from it
there.

The proof uses the Gauss–Green duality lemmas of `Gaussian.Perimeter.Coarea.TestFieldDuality` and
the measurable-selection lemmas of `Gaussian.Perimeter.Coarea.BoundarySelection`.
-/

namespace Gaussian

open scoped BigOperators _root_.MeasureTheory
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-!
## Smooth bounded coarea

The coarea formula in the `[0,1]`-valued form used by Mossel–Neeman (*Robust optimality of
Gaussian noise stability*) for the Ornstein–Uhlenbeck-smoothed functions in the proof of robust
Borell. The statements are for `C¹` (`ContDiff ℝ 1`) functions, with the gradient `gradient'`.
-/

/--
If `t ↦ Per({u > t})` is measurable, finite for a.e. `t ∈ (0,1]`, and has integrable `toReal` on
`(0,1]`, then `∫⁻_{(0,1]} Per({u > t}) dt < ∞`.
-/
lemma strictCoareaIoc_hlin_strict_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  exact hlin_superlevel_of_ae_finite_and_integrable_toReal
    (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict

/--
For measurable `u`, under the hypotheses of `strictCoareaIoc_hlin_strict_of_finite_inputs`,
`∫⁻_{(0,1]} Per({u ≥ t}) dt < ∞`; the perimeters of `{u ≥ t}` and `{u > t}` agree for a.e. `t`.
-/
lemma strictCoareaIoc_hlinGE_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    strictCoareaIoc_hlin_strict_of_finite_inputs
      (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict
  exact hlin_superlevelGE_of_hlin_superlevel_of_measurable
    (n := n) (u := u) hu_meas hlin_strict

/--
If a sequence of test fields `Fseq` computes `Per({u > t})` as the supremum of
`|BF({u > t}, Fseq k)|` over `k`, for every `t`, then `t ↦ Per({u > t})` is measurable.
-/
theorem strictCoareaIoc_hmeas_strict_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)) :
    Measurable (fun t : ℝ =>
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  have hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))) := by
    intro k
    exact measurable_boundaryFunctional_superlevelSet
      (n := n) (u := u) (F := Fseq k) hu_meas
  exact measurable_gaussianPerimeter_superlevel_of_sSup_countable
    (n := n) (u := u) Fseq hmeasBoundary hrep

/--
`t ↦ Per({u > t})` is measurable. The proof uses only measurability of `u`, through a countable
representation of the perimeter (`exists_countable_superlevel_rep_of_measurable`).
-/
theorem strictCoareaIoc_hmeas_strict_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    Measurable (fun t : ℝ =>
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  let _ : ContDiff ℝ 1 u := hu_smooth
  let _ : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := hu01
  let _ :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n) := hu_int
  rcases exists_countable_superlevel_rep_of_measurable
      (n := n) (u := u) hu_meas with ⟨Fseq, hrep⟩
  exact strictCoareaIoc_hmeas_strict_of_countable_rep
    (n := n) (u := u) hu_meas Fseq hrep

/-- Dual near-attainment implies the strict coarea upper bound: if for every `ε > 0` some test
field `F` satisfies `∫_{(0,1]} Per({u > t}) dt - ε ≤ |∫_{(0,1]} BF({u > t}, F) dt|`, then
`∫_{(0,1]} Per({u > t}) dt ≤ ∫ |∇u| dγ`. -/
theorem strictCoareaIoc_hstrict_of_contDiff_of_duality
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hdual :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact strictCoareaIoc_hstrict_of_boundaryFunctional_duality
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hdual

/--
The strict coarea upper bound `∫_{(0,1]} Per({u > t}) dt ≤ ∫ |∇u| dγ` implies dual
near-attainment: for every `ε > 0` some test field `F` satisfies
`∫_{(0,1]} Per({u > t}) dt - ε ≤ |∫_{(0,1]} BF({u > t}, F) dt|`.

The proof takes `F` with `∫ ⟪∇u, F⟫ dγ ≥ ∫ |∇u| dγ - ε/2`, bounds this pairing by
`|∫ u div_γ F dγ|` (Gaussian integration by parts), and writes `∫ u div_γ F dγ` as
`∫_{(0,1]} BF({u > t}, F) dt` (layer cake).
-/
lemma strictCoareaIoc_hdual_of_hstrict
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) :
    ∀ ε > 0,
      ∃ F : GaussianTestField n,
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
          |∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro ε hε
  rcases exists_gaussianTestField_integral_l2Norm_grad_sub_le_integral_dot
      (n := n) (u := u) hu_smooth hu_int (ε := ε / 2) (hε := by linarith) with ⟨F, hFdot⟩
  have hFpair :
      (∫ x : Fin n → ℝ, (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)) ≤
        |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
          ∂(gaussianPi n)| :=
    integral_grad_dot_le_abs_integral_mul_gaussianDiv (n := n) (u := u) hu_smooth F
  have hFpair' :
      (∫ x : Fin n → ℝ, (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)) ≤
        |∫ t in Set.Ioc (0 : ℝ) 1,
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
    calc
      (∫ x : Fin n → ℝ, (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n))
          ≤ |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
                ∂(gaussianPi n)| := hFpair
      _ = |∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
            simp [integral_boundaryFunctional_superlevelSet_eq_integral_mul_gaussianDiv
              (n := n) (u := u) (F := F) hu_meas hu01]
  have hsub :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
      |∫ t in Set.Ioc (0 : ℝ) 1,
        gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
    linarith
  exact ⟨F, hsub⟩

/--
For `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`, dual near-attainment is equivalent to the
strict coarea upper bound `∫_{(0,1]} Per({u > t}) dt ≤ ∫ |∇u| dγ`.
-/
lemma strictCoareaIoc_hdual_iff_hstrict
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∀ ε > 0,
      ∃ F : GaussianTestField n,
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
          |∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) ↔
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  constructor
  · intro hdual
    exact strictCoareaIoc_hstrict_of_contDiff_of_duality
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hdual
  · intro hstrict
    exact strictCoareaIoc_hdual_of_hstrict
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrict

/--
Dual near-attainment by a single sequence of test fields: if each `ε > 0` admits some test field,
then there is a sequence `Fseq` such that each `ε > 0` is attained by some `Fseq k`. The sequence
is chosen for `ε = 1 / (k + 1)`.
-/
lemma strictCoareaIoc_hdualCountExists_of_hdual
    (u : (Fin n → ℝ) → ℝ)
    (hdual :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  let I : ℝ :=
    ∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal
  let J : GaussianTestField n → ℝ := fun F =>
    |∫ t in Set.Ioc (0 : ℝ) 1,
      gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|
  have hdualI : ∀ ε > 0, ∃ F : GaussianTestField n, I - ε ≤ J F := by
    intro ε hε
    rcases hdual ε hε with ⟨F, hF⟩
    exact ⟨F, hF⟩
  choose Fseq hFseq using
    (fun k : ℕ => hdualI (1 / (k + 1 : ℝ)) (by positivity))
  refine ⟨Fseq, ?_⟩
  intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hsub : I - ε ≤ I - 1 / (k + 1 : ℝ) := by linarith
  exact le_trans hsub (hFseq k)

/--
The strict coarea upper bound implies dual near-attainment by a single sequence of test fields.
-/
lemma strictCoareaIoc_hdualCountExists_of_hstrict
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  have hdual :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| :=
    strictCoareaIoc_hdual_of_hstrict
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrict
  exact strictCoareaIoc_hdualCountExists_of_hdual
    (n := n) (u := u) hdual

/--
Dual near-attainment by a sequence of test fields implies the strict coarea upper bound.
-/
lemma strictCoareaIoc_hstrict_of_contDiff_of_hdualCount
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (Fseq : ℕ → GaussianTestField n)
    (hdualCount :
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact strictCoareaIoc_hstrict_of_boundaryFunctional_duality_countable
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 Fseq hdualCount

/--
`StrictCoareaIocInputs u` holds if a sequence of test fields achieves dual near-attainment and
`∫⁻_{(0,1]} Per({u ≥ t}) dt < ∞`.
-/
lemma strictCoareaIocInputs_core_of_hdualCount_and_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (Fseq : ℕ → GaussianTestField n)
    (hdualCount :
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    strictCoareaIoc_hstrict_of_contDiff_of_hdualCount
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int Fseq hdualCount
  exact strictCoareaIocInputs_of_hstrict_and_hlinGE_measurable
    (n := n) (u := u) hmeas_strict hstrict hu_meas hlinGE

/--
Version of `strictCoareaIocInputs_core_of_hdualCount_and_hlinGE` with the sequence of test fields
given existentially.
-/
lemma strictCoareaIocInputs_core_of_hdualCountExists_and_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hdualCountExists :
      ∃ Fseq : ℕ → GaussianTestField n,
        ∀ ε > 0,
          ∃ k : ℕ,
            (∫ t in Set.Ioc (0 : ℝ) 1,
              (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  rcases hdualCountExists with ⟨Fseq, hdualCount⟩
  exact strictCoareaIocInputs_core_of_hdualCount_and_hlinGE
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int Fseq hdualCount hlinGE

/--
Version of `strictCoareaIoc_hstrict_of_contDiff_of_hdualCount` with the sequence of test fields
given existentially.
-/
lemma strictCoareaIoc_hstrict_of_contDiff_of_hdualCountExists
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hdualCountExists :
      ∃ Fseq : ℕ → GaussianTestField n,
        ∀ ε > 0,
          ∃ k : ℕ,
            (∫ t in Set.Ioc (0 : ℝ) 1,
              (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  rcases hdualCountExists with ⟨Fseq, hdualCount⟩
  exact strictCoareaIoc_hstrict_of_contDiff_of_hdualCount
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int Fseq hdualCount

/--
`StrictCoareaIocInputs u` holds if some sequence of test fields achieves dual near-attainment and
`∫⁻_{(0,1]} Per({u > t}) dt < ∞`.
-/
lemma strictCoareaIocInputs_core_of_hdualCountExists_and_hlin_strict
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hdualCountExists :
      ∃ Fseq : ℕ → GaussianTestField n,
        ∀ ε > 0,
          ∃ k : ℕ,
            (∫ t in Set.Ioc (0 : ℝ) 1,
              (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    strictCoareaIoc_hstrict_of_contDiff_of_hdualCountExists
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hdualCountExists
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hstrictFinite :
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤) ∧
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    constructor
    · exact ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
        (n := n) (u := u) hmeas_strict hlin_strict
    · exact integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
        (n := n) (u := u) hmeas_strict hlin_strict
  rcases hstrictFinite with ⟨hfin_strict_ae, hint_strict⟩
  have hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ :=
    strictCoareaIoc_hlinGE_of_finite_inputs
      (n := n) (u := u) hu_meas hmeas_strict hfin_strict_ae hint_strict
  exact strictCoareaIocInputs_of_hstrict_and_hlinGE_measurable
    (n := n) (u := u) hmeas_strict hstrict hu_meas hlinGE

/--
For `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`: if `Per({u > t})` is finite for a.e.
`t ∈ (0,1]` and its `toReal` is integrable on `(0,1]`, then `∫⁻_{(0,1]} Per({u ≥ t}) dt < ∞`.
-/
theorem strictCoareaIoc_hlinGE_of_contDiff_of_strictFiniteInputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact strictCoareaIoc_hlinGE_of_finite_inputs
    (n := n) (u := u) hu_meas hmeas_strict hfin_strict_ae hint_strict

/--
If `t ↦ Per({u > t})` is measurable and `∫⁻_{(0,1]} Per({u > t}) dt < ∞`, then `Per({u > t})` is
finite for a.e. `t ∈ (0,1]` and its `toReal` is integrable on `(0,1]`.
-/
lemma strictCoareaIoc_strictFiniteInputs_of_hlin_strict
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤) ∧
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  constructor
  · exact ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
      (n := n) (u := u) hmeas_strict hlin_strict
  · exact integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
      (n := n) (u := u) hmeas_strict hlin_strict

/--
Tonelli step of the strict coarea upper bound: for each smoothing scale `ε_k = epsSeq k`,
`∫⁻_{(0,1]} ∫⁻ η_k(u(x) - t) |∇u(x)| dγ(x) dt ≤ ∫⁻ |∇u| dγ`, where `η_k` is the one-sided
smooth-step kernel, whose integral over `t ∈ (0,1]` is at most one.

Used with `strictCoareaIoc_fatou_oneSidedKernel_bound`.
-/
lemma strictCoareaIoc_tonelli_oneSidedKernel_bound
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (k : ℕ) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal
              (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                (u x - t)) *
            ENNReal.ofReal
              (l2Norm (n := n) (fun i => gradient' u x i))
          ∂(gaussianPi n)) ≤
      ∫⁻ x : Fin n → ℝ,
        ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) ∂(gaussianPi n) := by
  classical
  let ε : ℝ := Gaussian.BV.epsSeq k
  have hε : 0 < ε := Gaussian.BV.epsSeq_pos k
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  let g : ℝ → (Fin n → ℝ) → ENNReal := fun t x =>
    ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u x - t)) *
      ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
  have hg_meas : Measurable (Function.uncurry g) := by
    have hmeas_gradVec : Measurable fun x : Fin n → ℝ => (fun i : Fin n => gradient' u x i) := by
      classical
      rw [measurable_pi_iff]
      intro i
      simpa using
        (continuous_gradient_component_of_contDiff_one (n := n) u hu_smooth i).measurable
    have hmeas_grad :
        Measurable fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i) :=
      (measurable_l2Norm (n := n)).comp hmeas_gradVec
    have hker_meas : Measurable (Gaussian.BV.oneSidedKernel (ε := ε) hε) :=
      (Gaussian.BV.continuous_oneSidedKernel (ε := ε) hε).measurable
    have hsub_meas : Measurable fun p : ℝ × (Fin n → ℝ) => u p.2 - p.1 := by
      exact (hu_meas.comp measurable_snd).sub measurable_fst
    have hmeas1 :
        Measurable fun p : ℝ × (Fin n → ℝ) =>
          ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u p.2 - p.1)) := by
      exact (ENNReal.measurable_ofReal.comp (hker_meas.comp hsub_meas))
    have hmeas2 :
        Measurable fun p : ℝ × (Fin n → ℝ) =>
          ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u p.2 i)) := by
      exact (ENNReal.measurable_ofReal.comp (hmeas_grad.comp measurable_snd))
    change Measurable (fun p : ℝ × (Fin n → ℝ) =>
      ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u p.2 - p.1)) *
        ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u p.2 i)))
    exact hmeas1.mul hmeas2
  have hswap :
      (∫⁻ t : ℝ, ∫⁻ x : Fin n → ℝ, g t x ∂(gaussianPi n) ∂ν) =
        ∫⁻ x : Fin n → ℝ, ∫⁻ t : ℝ, g t x ∂ν ∂(gaussianPi n) := by
    -- `lintegral_lintegral_swap` is stated with `AEMeasurable` on the product measure.
    simpa using (MeasureTheory.lintegral_lintegral_swap (μ := ν) (ν := gaussianPi n)
      (f := g) (hf := hg_meas.aemeasurable))
  -- rewrite the left side as the stated restricted `lintegral`
  have hL :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ∫⁻ x : Fin n → ℝ, g t x ∂(gaussianPi n)) =
        (∫⁻ t : ℝ, ∫⁻ x : Fin n → ℝ, g t x ∂(gaussianPi n) ∂ν) := by
    rfl
  -- pointwise bound on the inner `t`-integral using the kernel mass bound on `Ioc (0,1]`
  have hpoint :
      ∀ x : Fin n → ℝ,
        (∫⁻ t : ℝ, g t x ∂ν) ≤
          ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) := by
    intro x
    have hker_meas :
        Measurable fun t : ℝ =>
          ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u x - t)) := by
      have hker : Measurable (Gaussian.BV.oneSidedKernel (ε := ε) hε) :=
        (Gaussian.BV.continuous_oneSidedKernel (ε := ε) hε).measurable
      have hsub : Measurable fun t : ℝ => u x - t := measurable_const.sub measurable_id
      exact (ENNReal.measurable_ofReal.comp (hker.comp hsub))
    have hmul :
        (∫⁻ t : ℝ, g t x ∂ν) =
          (∫⁻ t : ℝ, ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u x - t)) ∂ν) *
            ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) := by
      -- `t ↦ g t x` is `t ↦ f t * c` with `c` constant in `t`.
      simp [g,
        MeasureTheory.lintegral_mul_const (μ := ν)
          (r := ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))) hker_meas]
    have hker_le :
        (∫⁻ t in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u x - t))) ≤ 1 := by
      simpa [ε] using
        (Gaussian.BV.lintegral_Ioc_ofReal_oneSidedKernel_sub_le_one (ε := ε) (hε := hε) (y := u x))
    rw [hmul]
    have hmass :
        (∫⁻ t : ℝ,
            ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u x - t)) ∂ν) ≤ 1 := by
      simpa [ν] using hker_le
    have hmul_le :
        (∫⁻ t : ℝ,
              ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u x - t)) ∂ν) *
            ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) ≤
          (1 : ENNReal) * ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) := by
      exact mul_le_mul_of_nonneg_right hmass (by simp)
    simpa [one_mul, mul_assoc] using hmul_le
  -- integrate the pointwise bound in `x`
  calc
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x : Fin n → ℝ, g t x ∂(gaussianPi n))
        = ∫⁻ x : Fin n → ℝ, ∫⁻ t : ℝ, g t x ∂ν ∂(gaussianPi n) := by
            simpa [hL] using hswap
    _ ≤ ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) ∂(gaussianPi n) := by
          refine MeasureTheory.lintegral_mono ?_
          intro x
          exact hpoint x

/--
Fatou step of the strict coarea upper bound: for the one-sided smooth-step kernels `η_k`,
`∫⁻_{(0,1]} liminf_k ∫⁻ η_k(u - t) |∇u| dγ dt ≤ liminf_k ∫⁻_{(0,1]} ∫⁻ η_k(u - t) |∇u| dγ dt`.
-/
lemma strictCoareaIoc_fatou_oneSidedKernel_bound
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        Filter.liminf
            (fun k : ℕ =>
              ∫⁻ x : Fin n → ℝ,
                ENNReal.ofReal
                    (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                      (u x - t)) *
                  ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                ∂(gaussianPi n))
            Filter.atTop) ≤
      Filter.liminf
          (fun k : ℕ =>
            ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ∫⁻ x : Fin n → ℝ,
                ENNReal.ofReal
                    (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                      (u x - t)) *
                  ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                ∂(gaussianPi n))
          Filter.atTop := by
  classical
  -- `∫ liminf ≤ liminf ∫` with measurability discharged by Tonelli-measurability.
  have hG_meas :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal
                (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                  (u x - t)) *
              ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
            ∂(gaussianPi n)) := by
    intro k
    let ε : ℝ := Gaussian.BV.epsSeq k
    have hε : 0 < ε := Gaussian.BV.epsSeq_pos k
    let g : ℝ → (Fin n → ℝ) → ENNReal := fun t x =>
      ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u x - t)) *
        ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
    have hg_meas : Measurable (Function.uncurry g) := by
      have hmeas_gradVec : Measurable fun x : Fin n → ℝ => (fun i : Fin n => gradient' u x i) := by
        classical
        rw [measurable_pi_iff]
        intro i
        simpa using
          (continuous_gradient_component_of_contDiff_one (n := n) u hu_smooth i).measurable
      have hmeas_grad :
          Measurable fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i) :=
        (measurable_l2Norm (n := n)).comp hmeas_gradVec
      have hker_meas : Measurable (Gaussian.BV.oneSidedKernel (ε := ε) hε) :=
        (Gaussian.BV.continuous_oneSidedKernel (ε := ε) hε).measurable
      have hsub_meas : Measurable fun p : ℝ × (Fin n → ℝ) => u p.2 - p.1 := by
        exact (hu_meas.comp measurable_snd).sub measurable_fst
      have hmeas1 :
          Measurable fun p : ℝ × (Fin n → ℝ) =>
            ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u p.2 - p.1)) := by
        exact (ENNReal.measurable_ofReal.comp (hker_meas.comp hsub_meas))
      have hmeas2 :
          Measurable fun p : ℝ × (Fin n → ℝ) =>
            ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u p.2 i)) := by
        exact (ENNReal.measurable_ofReal.comp (hmeas_grad.comp measurable_snd))
      change Measurable (fun p : ℝ × (Fin n → ℝ) =>
        ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε) hε (u p.2 - p.1)) *
          ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u p.2 i)))
      exact hmeas1.mul hmeas2
    -- Tonelli-measurability: `t ↦ ∫⁻ x, g t x` is measurable.
    simpa [g, ε] using (Measurable.lintegral_prod_right (ν := gaussianPi n) hg_meas)
  -- apply Fatou
  simpa using
    (MeasureTheory.lintegral_liminf_le
      (μ := (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
      (f := fun k t =>
        ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal
              (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                (u x - t)) *
            ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
          ∂(gaussianPi n))
    (h_meas := hG_meas))

/--
Per-level step of the strict coarea upper bound: for `t ∈ (0,1]`,
`Per({u > t}) ≤ liminf_k ∫⁻ η_k(u - t) |∇u| dγ`.

The smooth steps `φ_k(u - t)` converge pointwise to the indicator of `{u > t}`, and the gradient
of each has norm `η_k(u - t) |∇u|`. Integrating this inequality in `t` and applying the Fatou and
Tonelli steps gives `strictCoareaIoc_lintegral_gaussianPerimeter_superlevel_le_of_contDiff`.
-/
lemma strictCoareaIoc_perLevel_gaussianPerimeter_le_liminf_oneSidedKernel
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≤
      Filter.liminf
          (fun k : ℕ =>
            ∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal
                  (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                    (u x - t)) *
                ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
              ∂(gaussianPi n))
          Filter.atTop := by
  classical
  let A : Set (Fin n → ℝ) := superlevelSet (n := n) u t
  have hA_meas : MeasurableSet A := measurableSet_superlevelSet (n := n) hu_meas t
  let ε : ℕ → ℝ := Gaussian.BV.epsSeq
  have hεpos : ∀ k : ℕ, 0 < ε k := Gaussian.BV.epsSeq_pos
  let uk : ℕ → (Fin n → ℝ) → ℝ := fun k x =>
    Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t)
  -- pointwise convergence to the strict indicator `{u > t}`
  have htend_indicator :
      ∀ x : Fin n → ℝ,
        Filter.Tendsto (fun k : ℕ => uk k x) Filter.atTop
          (nhds (gaussianIndicator (n := n) A x)) := by
    intro x
    have htend :
        Filter.Tendsto (fun k : ℕ => uk k x) Filter.atTop
          (nhds (if 0 < u x - t then (1 : ℝ) else 0)) := by
      simpa [uk, ε] using Gaussian.BV.tendsto_oneSidedSmoothStep_epsSeq (s := u x - t)
    have hind :
        (if 0 < u x - t then (1 : ℝ) else 0) = gaussianIndicator (n := n) A x := by
      by_cases hx : x ∈ A
      · have hxt : t < u x := by simpa [A, superlevelSet] using hx
        have hpos : 0 < u x - t := by linarith
        simp [gaussianIndicator, setIndicator', A, hx, hpos]
      · have hnot : ¬ t < u x := by simpa [A, superlevelSet] using hx
        have hpos' : ¬ 0 < u x - t := by
          intro hpos
          have : t < u x := by linarith
          exact hnot this
        simp [gaussianIndicator, setIndicator', A, hx, hpos']
    rw [← hind]
    exact htend

  -- For each test field `F`, the boundary functional is the limit of the smooth-step approximants.
  have hF_bound :
      ∀ F : GaussianTestField n,
        ENNReal.ofReal
            (gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) ≤
          Filter.liminf
              (fun k : ℕ =>
                ∫⁻ x : Fin n → ℝ,
                  ENNReal.ofReal
                      (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                    ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                  ∂(gaussianPi n))
              Filter.atTop := by
    intro F
    let divF : (Fin n → ℝ) → ℝ := fun x =>
      gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x
    have hdivF_cont : Continuous divF :=
      continuous_gaussianDiv (n := n) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) F.contDiff
    have hdivF_int : MeasureTheory.Integrable divF (gaussianPi n) := by
      change MeasureTheory.Integrable
        (fun x : Fin n → ℝ => gaussianDiv (n := n)
          (F : (Fin n → ℝ) → (Fin n → ℝ)) x)
        (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      exact integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
        (hFdiff := F.contDiff) (hF := F.hasCompactSupport)
    let ak : ℕ → ℝ := fun k =>
      ∫ x : Fin n → ℝ, (uk k x) * divF x ∂(gaussianPi n)
    have hak_tendsto :
        Filter.Tendsto ak Filter.atTop
          (nhds (∫ x : Fin n → ℝ,
            gaussianIndicator (n := n) A x * divF x ∂(gaussianPi n))) := by
      -- dominated convergence with bound `|divF|`
      let μ : MeasureTheory.Measure (Fin n → ℝ) := gaussianPi n
      let fseq : ℕ → (Fin n → ℝ) → ℝ := fun k x => (uk k x) * divF x
      let f : (Fin n → ℝ) → ℝ := fun x => gaussianIndicator (n := n) A x * divF x
      have hmeas_seq :
          ∀ᶠ k : ℕ in Filter.atTop, MeasureTheory.AEStronglyMeasurable (fseq k) μ := by
        refine Filter.Eventually.of_forall ?_
        intro k
        have huk_meas : Measurable (uk k) := by
          have hΦ : ContDiff ℝ 1 (Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k)) :=
            Gaussian.BV.contDiff_oneSidedSmoothStep (ε := ε k) (hεpos k)
          have hv : ContDiff ℝ 1 (fun x : Fin n → ℝ => u x - t) := hu_smooth.sub contDiff_const
          have hcont : Continuous fun x : Fin n → ℝ =>
              Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t) :=
            (hΦ.continuous.comp hv.continuous)
          simpa [uk] using hcont.measurable
        have hdivF_meas : Measurable divF := hdivF_cont.measurable
        have : Measurable fun x => (uk k x) * divF x := (huk_meas.mul hdivF_meas)
        exact this.aestronglyMeasurable
      have hbound :
          ∀ᶠ k : ℕ in Filter.atTop, ∀ᵐ x : Fin n → ℝ ∂μ, ‖fseq k x‖ ≤ |divF x| := by
        refine Filter.Eventually.of_forall ?_
        intro k
        refine Filter.Eventually.of_forall ?_
        intro x
        have habs : |uk k x| ≤ 1 :=
          Gaussian.BV.abs_oneSidedSmoothStep_le_one (ε := ε k) (hε := hεpos k) (s := u x - t)
        calc
          ‖fseq k x‖ = |(uk k x) * divF x| := by simp [fseq, Real.norm_eq_abs]
          _ = |uk k x| * |divF x| := by simp [abs_mul]
          _ ≤ 1 * |divF x| := by gcongr
          _ = |divF x| := by ring
      have hlim :
          ∀ᵐ x : Fin n → ℝ ∂μ,
            Filter.Tendsto (fun k : ℕ => fseq k x) Filter.atTop (nhds (f x)) := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have htend := htend_indicator x
        -- multiply by constant `divF x`
        simpa [fseq, f, divF, ak] using (htend.mul tendsto_const_nhds)
      have hdom : MeasureTheory.Integrable (fun x : Fin n → ℝ => |divF x|) μ := hdivF_int.abs
      have hconv :=
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (μ := μ)
          (bound := fun x : Fin n → ℝ => |divF x|)
          hmeas_seq
          hbound
          hdom
          hlim
      simpa [ak, μ, fseq, f] using hconv
    have hBF_repr :
        gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
          ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x * divF x ∂(gaussianPi n) := by
      -- `gaussianBoundaryFunctional` uses `Set.indicator`; rewrite it to `gaussianIndicator`.
      unfold gaussianBoundaryFunctional
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      by_cases hx : x ∈ A
      · simp [gaussianIndicator, setIndicator', A, hx, divF]
      · simp [gaussianIndicator, setIndicator', A, hx, divF]
    have hAbs_le : ∀ k : ℕ,
        ENNReal.ofReal |ak k| ≤
          (∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
              ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) ∂(gaussianPi n)) := by
      intro k
      -- `|∫ uk divF| ≤ ∫ ‖∇(uk)‖` and `‖∇(uk)‖ = η(u-t)‖∇u‖`.
      have huk_smooth :
          ContDiff ℝ 1 (fun x : Fin n → ℝ =>
            Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t)) := by
        have hΦ : ContDiff ℝ 1 (Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k)) :=
          Gaussian.BV.contDiff_oneSidedSmoothStep (ε := ε k) (hεpos k)
        have hv : ContDiff ℝ 1 (fun x : Fin n → ℝ => u x - t) := hu_smooth.sub contDiff_const
        change ContDiff ℝ 1
          (Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) ∘
            fun x : Fin n → ℝ => u x - t)
        exact hΦ.comp hv
      -- integrability of `‖∇(uk)‖` via a uniform kernel bound and `hu_int`.
      have hKcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
      have hker_cont : Continuous fun s : ℝ => |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) s| :=
        (Gaussian.BV.continuous_oneSidedKernel (ε := ε k) (hεpos k)).abs
      rcases hKcomp.exists_bound_of_continuousOn (f := fun s : ℝ => |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) s|)
        (by simpa using hker_cont.continuousOn) with ⟨C0k, hC0k⟩
      -- Replace the raw bound constant by a nonnegative one: `Ck := max C0k 0`.
      set Ck : ℝ := max C0k 0
      have hCk : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) x| ≤ Ck := by
        intro x hx
        have h0 : ‖|Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) x|‖ ≤ C0k := hC0k x hx
        have h0' : |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) x| ≤ C0k := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using h0
        exact le_trans h0' (le_max_left _ _)
      have hCk_nonneg : 0 ≤ Ck := le_max_right _ _
      have hker_le : ∀ x : Fin n → ℝ,
          |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)| ≤ Ck := by
        intro x
        by_cases hpos : 0 ≤ u x - t
        · have ht0 : 0 < t := ht.1
          have hux1 : u x ≤ 1 := (hu01 x).2
          have hle1 : u x - t ≤ 1 := by linarith
          have hxmem : (u x - t) ∈ Set.Icc (0 : ℝ) 1 := ⟨hpos, hle1⟩
          simpa [Ck] using (hCk (u x - t) hxmem)
        · have hle0 : u x - t ≤ 0 := le_of_not_ge hpos
          have hz :
              Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t) = 0 :=
            Gaussian.BV.oneSidedKernel_eq_zero_of_le_zero (ε := ε k) (hε := hεpos k) hle0
          -- `0 ≤ Ck` by construction.
          simp [hz, hCk_nonneg]
      have hint_prod :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                l2Norm (n := n) (fun i => gradient' u x i))
            (gaussianPi n) := by
        have hker_meas :
            Measurable (fun x : Fin n → ℝ =>
              Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) := by
          have hsub : Measurable (fun x : Fin n → ℝ => u x - t) :=
            hu_meas.sub measurable_const
          exact (Gaussian.BV.continuous_oneSidedKernel (ε := ε k) (hεpos k)).measurable.comp hsub
        have hmul_meas :
            MeasureTheory.AEStronglyMeasurable
              (fun x : Fin n → ℝ =>
                (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                  l2Norm (n := n) (fun i => gradient' u x i))
              (gaussianPi n) := by
          exact hker_meas.aestronglyMeasurable.mul hu_int.aestronglyMeasurable
        have hCint :
            MeasureTheory.Integrable (fun x : Fin n → ℝ =>
                Ck * l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n) :=
          hu_int.const_mul Ck
        have hbound :
            ∀ᵐ x : Fin n → ℝ ∂(gaussianPi n),
              ‖(Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                  l2Norm (n := n) (fun i => gradient' u x i)‖ ≤
                Ck * l2Norm (n := n) (fun i => gradient' u x i) := by
          refine Filter.Eventually.of_forall ?_
          intro x
          have hnorm0 : 0 ≤ l2Norm (n := n) (fun i => gradient' u x i) :=
            l2Norm_nonneg (n := n) (v := fun i => gradient' u x i)
          have hker0 : 0 ≤ Ck := hCk_nonneg
          calc
            ‖(Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                l2Norm (n := n) (fun i => gradient' u x i)‖
                = |(Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                    l2Norm (n := n) (fun i => gradient' u x i)| := by
                      simp [Real.norm_eq_abs]
            _ = |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)| *
                  l2Norm (n := n) (fun i => gradient' u x i) := by
                    simp [abs_mul, abs_of_nonneg hnorm0]
            _ ≤ Ck * l2Norm (n := n) (fun i => gradient' u x i) := by
                  gcongr
                  exact hker_le x
        exact MeasureTheory.Integrable.mono' hCint hmul_meas hbound
      have hgrad_int :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              l2Norm (n := n) (fun i =>
                gradient' (fun x =>
                    Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t)) x i))
            (gaussianPi n) := by
        -- rewrite by the `l2Norm` chain rule identity and use `hint_prod`.
        have hEq :
            (fun x : Fin n → ℝ =>
              l2Norm (n := n) (fun i =>
                gradient' (fun x =>
                    Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t)) x i)) =
              (fun x : Fin n → ℝ =>
                |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)| *
                  l2Norm (n := n) (fun i => gradient' u x i)) := by
          funext x
          simpa using
            Gaussian.BV.l2Norm_grad_oneSidedSmoothStep_sub (n := n) (u := u) (t := t)
              (ε := ε k) (hε := hεpos k) hu_smooth x
        -- the kernel is nonnegative, so its absolute value is itself
        have hker_nn : ∀ x : Fin n → ℝ, 0 ≤ Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t) := by
          intro x
          exact Gaussian.BV.oneSidedKernel_nonneg (ε := ε k) (hε := hεpos k) (u x - t)
        have : MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n) := hint_prod
        have habs :
            MeasureTheory.Integrable
              (fun x : Fin n → ℝ =>
                |Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)| *
                  l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n) := by
          refine this.congr ?_
          refine Filter.Eventually.of_forall ?_
          intro x
          simp [abs_of_nonneg (hker_nn x)]
        simpa [hEq] using habs
      have habs_int :
          |ak k| ≤
            ∫ x : Fin n → ℝ,
              l2Norm (n := n) (fun i =>
                gradient' (fun x =>
                    Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t)) x i)
              ∂(gaussianPi n) := by
        have hbound :=
          abs_integral_mul_gaussianDiv_le_integral_l2Norm_grad
            (n := n)
            (u := fun x : Fin n → ℝ =>
              Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t))
            (hu_smooth := huk_smooth)
            (hu_int := hgrad_int)
            (F := F)
        simpa [ak, divF, uk] using hbound
      -- rewrite the RHS integral using the chain-rule identity
      have hRhs_eq :
          (∫ x : Fin n → ℝ,
              l2Norm (n := n) (fun i =>
                gradient' (fun x =>
                    Gaussian.BV.oneSidedSmoothStep (ε := ε k) (hεpos k) (u x - t)) x i)
              ∂(gaussianPi n)) =
            ∫ x : Fin n → ℝ,
              (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                l2Norm (n := n) (fun i => gradient' u x i)
              ∂(gaussianPi n) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with x
        have hEq :=
          Gaussian.BV.l2Norm_grad_oneSidedSmoothStep_sub (n := n) (u := u) (t := t)
            (ε := ε k) (hε := hεpos k) hu_smooth x
        have hnn : 0 ≤ Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t) :=
          Gaussian.BV.oneSidedKernel_nonneg (ε := ε k) (hε := hεpos k) (u x - t)
        simp [hEq, abs_of_nonneg hnn, mul_comm]
      have habs_int' :
          |ak k| ≤
            ∫ x : Fin n → ℝ,
              (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                l2Norm (n := n) (fun i => gradient' u x i)
              ∂(gaussianPi n) := by
        simpa [hRhs_eq] using habs_int
      have hprod_int :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                l2Norm (n := n) (fun i => gradient' u x i))
            (gaussianPi n) := hint_prod
      have h_ofReal :
          ENNReal.ofReal
              (∫ x : Fin n → ℝ,
                (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                  l2Norm (n := n) (fun i => gradient' u x i)
                ∂(gaussianPi n)) =
            ∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal
                ((Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                  l2Norm (n := n) (fun i => gradient' u x i))
              ∂(gaussianPi n) := by
        have hnn :
            (0 ≤ᵐ[gaussianPi n] fun x : Fin n → ℝ =>
              (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                l2Norm (n := n) (fun i => gradient' u x i)) := by
          refine Filter.Eventually.of_forall ?_
          intro x
          have h1 : 0 ≤ Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t) :=
            Gaussian.BV.oneSidedKernel_nonneg (ε := ε k) (hε := hεpos k) (u x - t)
          have h2 : 0 ≤ l2Norm (n := n) (fun i => gradient' u x i) :=
            l2Norm_nonneg (n := n) (v := fun i => gradient' u x i)
          exact mul_nonneg h1 h2
        simpa using (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hprod_int hnn)
      have hmul_eq :
          (∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal
                ((Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                  l2Norm (n := n) (fun i => gradient' u x i))
              ∂(gaussianPi n)) =
            (∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
              ∂(gaussianPi n)) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards with x
        have hnn1 : 0 ≤ Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t) :=
          Gaussian.BV.oneSidedKernel_nonneg (ε := ε k) (hε := hεpos k) (u x - t)
        have hnn2 : 0 ≤ l2Norm (n := n) (fun i => gradient' u x i) :=
          l2Norm_nonneg (n := n) (v := fun i => gradient' u x i)
        simp [ENNReal.ofReal_mul, hnn1]
      have hk_le :
          ENNReal.ofReal |ak k| ≤
            ENNReal.ofReal
              (∫ x : Fin n → ℝ,
                (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                  l2Norm (n := n) (fun i => gradient' u x i)
                ∂(gaussianPi n)) := by
        refine ENNReal.ofReal_le_ofReal habs_int'
      calc
        ENNReal.ofReal |ak k|
            ≤ ENNReal.ofReal
                (∫ x : Fin n → ℝ,
                  (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                    l2Norm (n := n) (fun i => gradient' u x i)
                  ∂(gaussianPi n)) := hk_le
        _ = ∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal
                ((Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                  l2Norm (n := n) (fun i => gradient' u x i))
              ∂(gaussianPi n) := h_ofReal
        _ = (∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
              ∂(gaussianPi n)) := hmul_eq
    have hak_abs_tendsto :
        Filter.Tendsto (fun k : ℕ => ENNReal.ofReal |ak k|) Filter.atTop
          (nhds (ENNReal.ofReal |∫ x : Fin n → ℝ,
            gaussianIndicator (n := n) A x * divF x ∂(gaussianPi n)|)) := by
      exact ENNReal.tendsto_ofReal (hak_tendsto.abs)
    have hliminf_eq :
        Filter.liminf (fun k : ℕ => ENNReal.ofReal |ak k|) Filter.atTop =
          ENNReal.ofReal |∫ x : Fin n → ℝ,
            gaussianIndicator (n := n) A x * divF x ∂(gaussianPi n)| := by
      simpa using hak_abs_tendsto.liminf_eq
    have hliminf_le :
        ENNReal.ofReal |∫ x : Fin n → ℝ,
            gaussianIndicator (n := n) A x * divF x ∂(gaussianPi n)| ≤
          Filter.liminf
              (fun k : ℕ =>
                ∫⁻ x : Fin n → ℝ,
                  ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                    ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                  ∂(gaussianPi n))
              Filter.atTop := by
      -- monotonicity of `liminf`
      have hmono :
          Filter.liminf (fun k : ℕ => ENNReal.ofReal |ak k|) Filter.atTop ≤
            Filter.liminf
                (fun k : ℕ =>
                  ∫⁻ x : Fin n → ℝ,
                    ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                      ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                    ∂(gaussianPi n))
                Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hAbs_le)
      simpa [hliminf_eq] using (le_trans (le_of_eq hliminf_eq.symm) hmono)
    have : ENNReal.ofReal
            (gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) ≤
          Filter.liminf
              (fun k : ℕ =>
                ∫⁻ x : Fin n → ℝ,
                  ENNReal.ofReal (Gaussian.BV.oneSidedKernel (ε := ε k) (hεpos k) (u x - t)) *
                    ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                  ∂(gaussianPi n))
              Filter.atTop := by
      -- chain `BF ≤ |BF| ≤ liminf ...` in `ENNReal` via `ENNReal.ofReal`.
      have hBF_le_abs :
          ENNReal.ofReal
              (gaussianBoundaryFunctional (n := n) (A := A)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) ≤
            ENNReal.ofReal
              |∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x * divF x ∂(gaussianPi n)| := by
        refine ENNReal.ofReal_le_ofReal ?_
        -- rewrite `BF` to the `gaussianIndicator` integral, then apply `le_abs_self`.
        simpa [hBF_repr] using
          (le_abs_self (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x * divF x ∂(gaussianPi n)))
      have h := le_trans hBF_le_abs hliminf_le
      simpa [hBF_repr] using h
    exact this

  -- bound the supremum defining the perimeter
  unfold gaussianPerimeter
  refine sSup_le ?_
  intro I hI
  rcases hI with hI | hI
  · rcases hI with ⟨F, rfl⟩
    exact hF_bound F
  · rcases Set.mem_singleton_iff.mp hI with rfl
    exact bot_le

/--
Strict coarea upper bound in `lintegral` form, for `C¹`, `[0,1]`-valued `u` with integrable
`|∇u|`:

`∫⁻_{t∈(0,1]} Per_γ({u > t}) dt ≤ ∫ |∇u| dγ`.
-/
theorem strictCoareaIoc_lintegral_gaussianPerimeter_superlevel_le_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≤
      ENNReal.ofReal
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) := by
  classical
  let f : ℝ → ENNReal := fun t =>
    gaussianPerimeter (n := n) (superlevelSet (n := n) u t)
  let g : ℝ → ENNReal := fun t =>
    Filter.liminf
        (fun k : ℕ =>
          ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal
                (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                  (u x - t)) *
              ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
            ∂(gaussianPi n))
        Filter.atTop

  have hfg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), f t ≤ g t := by
    have hmem :
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioc (0 : ℝ) 1 := by
      simpa using
        (MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) (s := Set.Ioc (0 : ℝ) 1)
          measurableSet_Ioc)
    filter_upwards [hmem] with t ht
    simpa [f, g] using
      (strictCoareaIoc_perLevel_gaussianPerimeter_le_liminf_oneSidedKernel
        (n := n) (u := u) hu_meas hu_smooth hu01 hu_int (t := t) ht)

  have h1 :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, f t) ≤
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, g t) := by
    exact MeasureTheory.lintegral_mono_ae hfg

  have h2 :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, g t) ≤
        Filter.liminf
            (fun k : ℕ =>
              ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                ∫⁻ x : Fin n → ℝ,
                  ENNReal.ofReal
                      (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                        (u x - t)) *
                    ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                  ∂(gaussianPi n))
            Filter.atTop := by
    simpa [g] using
      (strictCoareaIoc_fatou_oneSidedKernel_bound (n := n) (u := u) hu_meas hu_smooth)

  let C : ENNReal :=
    ∫⁻ x : Fin n → ℝ,
      ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) ∂(gaussianPi n)

  have h3 :
      Filter.liminf
          (fun k : ℕ =>
            ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ∫⁻ x : Fin n → ℝ,
                ENNReal.ofReal
                    (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                      (u x - t)) *
                  ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                ∂(gaussianPi n))
          Filter.atTop ≤ C := by
    have hforall :
        ∀ k : ℕ,
          (∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ∫⁻ x : Fin n → ℝ,
                ENNReal.ofReal
                    (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                      (u x - t)) *
                  ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                ∂(gaussianPi n)) ≤ C := by
      intro k
      simpa [C] using
        (strictCoareaIoc_tonelli_oneSidedKernel_bound (n := n) (u := u) hu_meas hu_smooth k)
    have hlim :
        Filter.liminf
            (fun k : ℕ =>
              ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                ∫⁻ x : Fin n → ℝ,
                  ENNReal.ofReal
                      (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                        (u x - t)) *
                    ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
                  ∂(gaussianPi n))
            Filter.atTop ≤
          Filter.liminf (fun _ : ℕ => C) Filter.atTop :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall hforall)
    simpa using (le_trans hlim (by simp))

  have hC_eq :
      C =
        ENNReal.ofReal
          (∫ x : Fin n → ℝ,
            l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) := by
    have hnn :
        (0 ≤ᵐ[gaussianPi n] fun x : Fin n → ℝ =>
          l2Norm (n := n) (fun i => gradient' u x i)) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      exact l2Norm_nonneg (n := n) (v := fun i => gradient' u x i)
    -- `∫⁻ ofReal = ofReal (∫)` for integrable, a.e.-nonnegative functions.
    simpa [C] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hu_int hnn).symm

  have hmain :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, f t) ≤ C :=
    le_trans (le_trans h1 h2) h3

  simpa [f, hC_eq] using hmain

/--
For `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`, `Per({u > t})` is finite for a.e.
`t ∈ (0,1]` and its `toReal` is integrable on `(0,1]`.
-/
theorem strictCoareaIoc_strictFiniteInputs_blocker_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤) ∧
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  -- Obtain finiteness from the strict lintegral estimate and measurable perimeter.
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
    -- The strict coarea upper bound in `lintegral` form implies finiteness.
    have hle :
        (∫⁻ t in Set.Ioc (0 : ℝ) 1,
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≤
          ENNReal.ofReal
            (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) := by
      exact strictCoareaIoc_lintegral_gaussianPerimeter_superlevel_le_of_contDiff
        (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
    have hR : (ENNReal.ofReal
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))) ≠ ⊤ := by
      simp
    exact ne_top_of_le_ne_top hR hle
  exact strictCoareaIoc_strictFiniteInputs_of_hlin_strict
    (n := n) (u := u) hmeas_strict hlin_strict

/--
Reduction of the hypothesis `hupgrade` of
`strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hupgrade` to convex
combinations: if for every sequence `Fseq`, `ε > 0`, real `S` and `N` there are weights
`w_0, …, w_N ≥ 0` with `∑ w_i ≤ 1` and `S - ε ≤ |∑ w_i ∫_{(0,1]} BF({u > t}, Fseq i) dt|`, then
`hupgrade` holds.

The hypothesis `hconv` is quantified over every real `S` while its right side is bounded
independently of `S`, so it never holds.
-/
theorem strictCoareaIoc_hupgrade_of_convex_prefix_lower_bound
    (u : (Fin n → ℝ) → ℝ)
    (hconv :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          ∃ w : ℕ → ℝ,
            (∀ i ∈ Finset.range (N + 1), 0 ≤ w i) ∧
            (Finset.sum (Finset.range (N + 1)) (fun i => w i)) ≤ 1 ∧
            S - ε ≤
              |Finset.sum (Finset.range (N + 1)) (fun i => w i *
                (∫ t in Set.Ioc (0 : ℝ) 1,
                  gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq i) : (Fin n → ℝ) → (Fin n → ℝ)))) )|) :
    ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
      0 < ε →
      ∀ S : ℝ, ∀ N : ℕ,
        S - ε ≤
          Finset.sum (Finset.range (N + 1)) (fun j =>
            ∫ t in Set.Ioc (0 : ℝ) 1,
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
        ∃ k : ℕ,
          S - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro Fseq ε hε S N _hsum
  rcases hconv Fseq ε hε S N with ⟨w, hw_nonneg, hw_sum_le_one, hconv_lb⟩
  let t : Finset ℕ := Finset.range (N + 1)
  have ht : t.Nonempty := by simp [t]
  have hconv_lb' :
      S - ε ≤
        |Finset.sum t (fun i => w i *
          (∫ s in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u s)
              (F := ((Fseq i) : (Fin n → ℝ) → (Fin n → ℝ)))) )| := by
    simpa [t] using hconv_lb
  rcases exists_mem_abs_integral_boundaryFunctional_superlevelSet_ge_of_convex_combination
      (n := n) (u := u) (t := t) ht (w := w) (F := fun i => Fseq i)
      (by simpa [t] using hw_nonneg) (by simpa [t] using hw_sum_le_one)
      hconv_lb' with ⟨k, hk, hk_lb⟩
  refine ⟨k, hk_lb⟩

/--
The convex-combination hypothesis of `strictCoareaIoc_hupgrade_of_convex_prefix_lower_bound`
follows from the single-index version `hindex` (some `k ≤ N` with
`S - ε ≤ |∫_{(0,1]} BF({u > t}, Fseq k) dt|`), using the weight vector supported at `k`.

Like `hconv`, `hindex` is quantified over every real `S`, so it never holds.
-/
theorem strictCoareaIoc_hconvPrefix_of_prefixIndexLowerBound
    (u : (Fin n → ℝ) → ℝ)
    (hindex :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          ∃ k ∈ Finset.range (N + 1),
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
      0 < ε →
      ∀ S : ℝ, ∀ N : ℕ,
        ∃ w : ℕ → ℝ,
          (∀ i ∈ Finset.range (N + 1), 0 ≤ w i) ∧
          (Finset.sum (Finset.range (N + 1)) (fun i => w i)) ≤ 1 ∧
          S - ε ≤
            |Finset.sum (Finset.range (N + 1)) (fun i => w i *
              (∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq i) : (Fin n → ℝ) → (Fin n → ℝ)))) )| := by
  intro Fseq ε hε S N
  rcases hindex Fseq ε hε S N with ⟨k, hk_mem, hk_lb⟩
  let w : ℕ → ℝ := fun i => if i = k then 1 else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hik : i = k
    · simp [w, hik]
    · simp [w, hik]
  · have hsum_eq :
      Finset.sum (Finset.range (N + 1)) (fun i => w i) = 1 := by
      simp [w, hk_mem]
    linarith
  · have hsum_eval :
      Finset.sum (Finset.range (N + 1)) (fun i => w i *
        (∫ t in Set.Ioc (0 : ℝ) 1,
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq i) : (Fin n → ℝ) → (Fin n → ℝ))))) =
        (∫ t in Set.Ioc (0 : ℝ) 1,
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))) := by
      simp [w, hk_mem]
    calc
      S - ε ≤
          |∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := hk_lb
      _ = |Finset.sum (Finset.range (N + 1)) (fun i => w i *
            (∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq i) : (Fin n → ℝ) → (Fin n → ℝ)))) )| := by
            simp [hsum_eval]



/--
For `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`, `∫⁻_{(0,1]} Per({u > t}) dt < ∞`.
-/
theorem strictCoareaIoc_hlin_strict_blocker_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  rcases strictCoareaIoc_strictFiniteInputs_blocker_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int with ⟨hfin_strict_ae, hint_strict⟩
  exact strictCoareaIoc_hlin_strict_of_finite_inputs
    (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict

/--
`∫⁻_{(0,1]} Per({u > t}) dt < ∞` from a.e. finiteness and integrability of the `toReal` of
`Per({u > t})` on `(0,1]`.
-/
theorem strictCoareaIoc_hlin_strict_blocker_of_contDiff_of_finiteInputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact strictCoareaIoc_hlin_strict_of_finite_inputs
    (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict

/--
Dual near-attainment by a sequence of test fields, from a.e. finiteness and integrability of
`Per({u > t})` on `(0,1]` and the hypothesis `hupgrade`: whenever
`S - ε ≤ ∑_{j ≤ N} ∫_{(0,1]} |BF({u > t}, Fseq j)| dt`, some single `k` has
`S - ε ≤ |∫_{(0,1]} BF({u > t}, Fseq k) dt|`.

`hupgrade` fails as soon as some test field `F` has `0 < ∫_{(0,1]} |BF({u > t}, F)| dt` (take
`Fseq` constant equal to `F`, `N = 1` and `S` twice that integral), so this statement only covers
degenerate `u`. The unconditional result is `strictCoareaIoc_hdualCountExists_blocker_of_contDiff`.
-/
theorem strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hupgrade
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hupgrade :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          S - ε ≤
            Finset.sum (Finset.range (N + 1)) (fun j =>
              ∫ t in Set.Ioc (0 : ℝ) 1,
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
          ∃ k : ℕ,
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  exact strictCoareaIoc_hdualCountExists_of_countable_rep_strictFiniteInputs_and_upgrade
    (n := n) (u := u) hu_meas hfin_ae hint hupgrade

/--
`hupgrade` follows from the single-index hypothesis `hprefix`, through
`strictCoareaIoc_hconvPrefix_of_prefixIndexLowerBound` and
`strictCoareaIoc_hupgrade_of_convex_prefix_lower_bound`. `hprefix` is quantified over every real
`S`, so it never holds.
-/
theorem strictCoareaIoc_hupgrade_of_contDiff_of_hprefixIndex
    (u : (Fin n → ℝ) → ℝ)
    (hprefix :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          ∃ k ∈ Finset.range (N + 1),
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
      0 < ε →
      ∀ S : ℝ, ∀ N : ℕ,
        S - ε ≤
          Finset.sum (Finset.range (N + 1)) (fun j =>
            ∫ t in Set.Ioc (0 : ℝ) 1,
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
        ∃ k : ℕ,
          S - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  have hconv :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          ∃ w : ℕ → ℝ,
            (∀ i ∈ Finset.range (N + 1), 0 ≤ w i) ∧
            (Finset.sum (Finset.range (N + 1)) (fun i => w i)) ≤ 1 ∧
            S - ε ≤
              |Finset.sum (Finset.range (N + 1)) (fun i => w i *
                (∫ t in Set.Ioc (0 : ℝ) 1,
                  gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq i) : (Fin n → ℝ) → (Fin n → ℝ)))) )| :=
    strictCoareaIoc_hconvPrefix_of_prefixIndexLowerBound
      (n := n) (u := u) hprefix
  exact strictCoareaIoc_hupgrade_of_convex_prefix_lower_bound
    (n := n) (u := u) hconv

/--
Dual near-attainment by a sequence of test fields, from a.e. finiteness and integrability of
`Per({u > t})` on `(0,1]` and the hypothesis `hprefix`, which never holds (see
`strictCoareaIoc_hupgrade_of_contDiff_of_hprefixIndex`).
-/
theorem strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hprefixIndex
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hprefix :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          ∃ k ∈ Finset.range (N + 1),
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  exact strictCoareaIoc_hdualCountExists_of_countable_rep_strictFiniteInputs_and_upgrade
    (n := n) (u := u) hu_meas hfin_ae hint
    (strictCoareaIoc_hupgrade_of_contDiff_of_hprefixIndex
      (n := n) (u := u) hprefix)

/--
Dual near-attainment by a sequence of test fields, from a.e. finiteness and integrability of
`Per({u > t})` on `(0,1]` and `hupgradeRep`, the hypothesis `hupgrade` restricted to sequences
that represent `Per({u > t})` as a countable supremum.

Repeating the first term of a representing sequence keeps it representing, so `hupgradeRep`
fails whenever `0 < ∫_{(0,1]} Per({u > t}) dt < ∞`.
-/
theorem strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hupgradeRep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hupgradeRep :
      ∀ (Fseq : ℕ → GaussianTestField n),
        (∀ t : ℝ,
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
            sSup
              (Set.range fun k : ℕ =>
                ENNReal.ofReal
                  |gaussianBoundaryFunctional (n := n)
                      (A := superlevelSet (n := n) u t)
                      (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)) →
        ∀ (ε : ℝ), 0 < ε →
          ∀ S : ℝ, ∀ N : ℕ,
            S - ε ≤
              Finset.sum (Finset.range (N + 1)) (fun j =>
                ∫ t in Set.Ioc (0 : ℝ) 1,
                  |gaussianBoundaryFunctional (n := n)
                      (A := superlevelSet (n := n) u t)
                      (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
            ∃ k : ℕ,
              S - ε ≤
                |∫ t in Set.Ioc (0 : ℝ) 1,
                  gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  exact strictCoareaIoc_hdualCountExists_of_countable_rep_strictFiniteInputs_and_upgradeRep
    (n := n) (u := u) hu_meas hfin_ae hint hupgradeRep

/--
Strict coarea upper bound from a.e. finiteness and integrability of `Per({u > t})` on `(0,1]` and
the hypothesis `hprefix`, which never holds. The unconditional bound is
`strictCoareaIoc_hstrict_blocker_of_contDiff`.
-/
theorem strictCoareaIoc_hstrict_of_contDiff_of_strictFiniteInputs_and_hprefixIndex
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hprefix :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          ∃ k ∈ Finset.range (N + 1),
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hdualCountExists :
      ∃ Fseq : ℕ → GaussianTestField n,
        ∀ ε > 0,
          ∃ k : ℕ,
            (∫ t in Set.Ioc (0 : ℝ) 1,
              (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| :=
    strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hprefixIndex
      (n := n) (u := u) hu_meas hfin_ae hint hprefix
  exact strictCoareaIoc_hstrict_of_contDiff_of_hdualCountExists
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hdualCountExists

/--
Strict coarea upper bound from a.e. finiteness and integrability of `Per({u > t})` on `(0,1]` and
the hypothesis `hupgradeRep` of
`strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hupgradeRep`.
-/
theorem strictCoareaIoc_hstrict_of_contDiff_of_strictFiniteInputs_and_hupgradeRep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hupgradeRep :
      ∀ (Fseq : ℕ → GaussianTestField n),
        (∀ t : ℝ,
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
            sSup
              (Set.range fun k : ℕ =>
                ENNReal.ofReal
                  |gaussianBoundaryFunctional (n := n)
                      (A := superlevelSet (n := n) u t)
                      (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)) →
        ∀ (ε : ℝ), 0 < ε →
          ∀ S : ℝ, ∀ N : ℕ,
            S - ε ≤
              Finset.sum (Finset.range (N + 1)) (fun j =>
                ∫ t in Set.Ioc (0 : ℝ) 1,
                  |gaussianBoundaryFunctional (n := n)
                      (A := superlevelSet (n := n) u t)
                      (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
            ∃ k : ℕ,
              S - ε ≤
                |∫ t in Set.Ioc (0 : ℝ) 1,
                  gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hdualCountExists :
      ∃ Fseq : ℕ → GaussianTestField n,
        ∀ ε > 0,
          ∃ k : ℕ,
            (∫ t in Set.Ioc (0 : ℝ) 1,
              (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| :=
    strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hupgradeRep
      (n := n) (u := u) hu_meas hfin_ae hint hupgradeRep
  exact strictCoareaIoc_hstrict_of_contDiff_of_hdualCountExists
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hdualCountExists

/--
Strict coarea upper bound from a.e. finiteness and integrability of `Per({u > t})` on `(0,1]` and
the hypothesis `hupgrade` of
`strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hupgrade`.
-/
theorem strictCoareaIoc_hstrict_of_contDiff_of_strictFiniteInputs_and_hupgrade
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hupgrade :
      ∀ (Fseq : ℕ → GaussianTestField n) (ε : ℝ),
        0 < ε →
        ∀ S : ℝ, ∀ N : ℕ,
          S - ε ≤
            Finset.sum (Finset.range (N + 1)) (fun j =>
              ∫ t in Set.Ioc (0 : ℝ) 1,
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
          ∃ k : ℕ,
            S - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hdualCountExists :
      ∃ Fseq : ℕ → GaussianTestField n,
        ∀ ε > 0,
          ∃ k : ℕ,
            (∫ t in Set.Ioc (0 : ℝ) 1,
              (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
              |∫ t in Set.Ioc (0 : ℝ) 1,
                gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| :=
    strictCoareaIoc_hdualCountExists_of_contDiff_of_strictFiniteInputs_and_hupgrade
      (n := n) (u := u) hu_meas hfin_ae hint hupgrade
  exact strictCoareaIoc_hstrict_of_contDiff_of_hdualCountExists
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hdualCountExists

/--
Strict coarea upper bound for `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`:
`∫_{(0,1]} Per({u > t}) dt ≤ ∫ |∇u| dγ`. This is the real-valued form of
`strictCoareaIoc_lintegral_gaussianPerimeter_superlevel_le_of_contDiff`.
-/
theorem strictCoareaIoc_hstrict_blocker_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  -- Convert the `lintegral` bound to a real integral bound via `integral_toReal`.
  let f : ℝ → ENNReal := fun t =>
    gaussianPerimeter (n := n) (superlevelSet (n := n) u t)
  have hle_lintegral :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, f t) ≤
        ENNReal.ofReal
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) := by
    simpa [f] using
      (strictCoareaIoc_lintegral_gaussianPerimeter_superlevel_le_of_contDiff
        (n := n) (u := u) hu_meas hu_smooth hu01 hu_int)
  have hR_ne_top :
      ENNReal.ofReal
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≠ ⊤ := by
    simp
  have hlin_ne_top : (∫⁻ t in Set.Ioc (0 : ℝ) 1, f t) ≠ ⊤ :=
    ne_top_of_le_ne_top hR_ne_top hle_lintegral
  have hmeas_strict :
      Measurable (fun t : ℝ => f t) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), f t < ⊤ := by
    -- `lintegral` finiteness implies `f t ≠ ⊤` a.e., hence `< ∞` a.e.
    have hne_top :
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), f t ≠ ⊤ := by
      exact ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
        (n := n) (u := u) (by simpa [f] using hmeas_strict) hlin_ne_top
    filter_upwards [hne_top] with t ht
    simpa [lt_top_iff_ne_top] using ht
  have hint_toReal :
      (∫ t in Set.Ioc (0 : ℝ) 1, (f t).toReal) =
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, f t).toReal := by
    -- `integral_toReal` on the restricted measure.
    simpa using
      (MeasureTheory.integral_toReal (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
        (f := f) hmeas_strict.aemeasurable hfin_ae)
  have htoReal_le :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, f t).toReal ≤
        (ENNReal.ofReal
            (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))).toReal :=
    ENNReal.toReal_mono hR_ne_top hle_lintegral
  have hrhs :
      (ENNReal.ofReal
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))).toReal =
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
    have hnonneg :
        0 ≤ ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
      refine MeasureTheory.integral_nonneg ?_
      intro x
      exact l2Norm_nonneg (n := n) (v := fun i => gradient' u x i)
    simp [ENNReal.toReal_ofReal, hnonneg]
  have :
      (∫ t in Set.Ioc (0 : ℝ) 1, (f t).toReal) ≤
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
    -- `∫ toReal f = (∫⁻ f).toReal` and `toReal` is monotone.
    simpa [hint_toReal, hrhs] using htoReal_le
  simpa [f] using this

/--
For `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`, dual near-attainment holds for a single
sequence of test fields: there is `Fseq` such that for each `ε > 0` some `k` satisfies
`∫_{(0,1]} Per({u > t}) dt - ε ≤ |∫_{(0,1]} BF({u > t}, Fseq k) dt|`.
-/
theorem strictCoareaIoc_hdualCountExists_blocker_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    strictCoareaIoc_hstrict_blocker_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact strictCoareaIoc_hdualCountExists_of_hstrict
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrict

/--
For `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`, the strict coarea upper bound is equivalent
to dual near-attainment by a single sequence of test fields.
-/
theorem strictCoareaIoc_hstrict_iff_hdualCountExists_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    ((∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ↔
    (∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  constructor
  · intro hstrict
    exact strictCoareaIoc_hdualCountExists_of_hstrict
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrict
  · intro hdualCountExists
    exact strictCoareaIoc_hstrict_of_contDiff_of_hdualCountExists
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hdualCountExists

/--
The same equivalence as `strictCoareaIoc_hstrict_iff_hdualCountExists_of_contDiff`.
-/
theorem strictCoareaIoc_blocker_iff_hdualCountExists_blocker_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    ((∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ↔
    (∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  exact strictCoareaIoc_hstrict_iff_hdualCountExists_of_contDiff
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int

/--
`StrictCoareaIocInputs u` holds for `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`.

The proof assembles measurability of `t ↦ Per({u > t})`, the strict upper bound, and finiteness
of `∫⁻_{(0,1]} Per({u > t}) dt`.
-/
theorem strictCoareaIocInputs_core_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    StrictCoareaIocInputs (n := n) u := by
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    strictCoareaIoc_hstrict_blocker_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    strictCoareaIoc_hlin_strict_blocker_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact strictCoareaIocInputs_of_core_measurable
    (n := n) (u := u) hu_meas hmeas_strict hstrict hlin_strict

/--
Dual near-attainment for `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`: for each `ε > 0` some
test field `F` satisfies `∫_{(0,1]} Per({u > t}) dt - ε ≤ |∫_{(0,1]} BF({u > t}, F) dt|`.
-/
theorem strictCoareaIoc_hdual_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    ∀ ε > 0,
      ∃ F : GaussianTestField n,
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
          |∫ t in Set.Ioc (0 : ℝ) 1,
            gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    strictCoareaIoc_hstrict_blocker_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact strictCoareaIoc_hdual_of_hstrict
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrict

/-- Strict coarea upper bound `∫_{(0,1]} Per({u > t}) dt ≤ ∫ |∇u| dγ` for `C¹`, `[0,1]`-valued
`u` with integrable `|∇u|` (the statement of `strictCoareaIoc_hstrict_blocker_of_contDiff`). -/
theorem strictCoareaIoc_hstrict_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact strictCoareaIoc_hstrict_blocker_of_contDiff
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int

/-- For `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`, finiteness of
`∫⁻_{(0,1]} Per({u ≥ t}) dt` implies finiteness of `∫⁻_{(0,1]} Per({u > t}) dt`; the two
perimeters agree for a.e. `t`. -/
theorem strictCoareaIoc_hlin_strict_of_contDiff_of_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas
  have hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ :=
    ae_gaussianPerimeter_superlevel_ne_top_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  have hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevel_strict_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  exact strictCoareaIoc_hlin_strict_of_finite_inputs
    (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict

/-- `∫⁻_{(0,1]} Per({u > t}) dt < ∞` for `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`. -/
theorem strictCoareaIoc_hlin_strict_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  exact strictCoareaIoc_hlin_strict_blocker_of_contDiff
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int

/-- `∫⁻_{(0,1]} Per({u ≥ t}) dt < ∞` for `C¹`, `[0,1]`-valued `u` with integrable `|∇u|`. -/
theorem strictCoareaIoc_hlinGE_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    strictCoareaIoc_hlin_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact hlin_superlevelGE_of_hlin_superlevel_of_measurable
    (n := n) (u := u) hu_meas hlin_strict

/-- Coarea formula for strict superlevel sets: `∫_{(0,1]} Per({u > t}) dt = ∫ |∇u| dγ` for `C¹`,
`[0,1]`-valued `u` with integrable `|∇u|`. -/
theorem strictCoareaIoc_hstrictEq_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hmeas_strict :
      Measurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    strictCoareaIoc_hstrict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    strictCoareaIoc_hlin_strict_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  have hGE_eq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    gaussian_coarea_contDiff_Ioc_eq_of_hstrict_and_hlin_strict_measurable
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
      hmeas_strict hstrict hlin_strict
  have hGE_eq_strict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) :=
    integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_measurable
      (n := n) (u := u) hu_meas
  have hstrict_eq_GE :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) := by
    simpa using hGE_eq_strict.symm
  exact hstrict_eq_GE.trans hGE_eq

/-- `StrictCoareaIocInputs u` for `C¹`, `[0,1]`-valued `u` with integrable `|∇u|` (the statement of
`strictCoareaIocInputs_core_of_contDiff`). -/
theorem strictCoareaIocInputs_of_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    StrictCoareaIocInputs (n := n) u := by
  exact strictCoareaIocInputs_core_of_contDiff
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int

/--
Upper bound in the Gaussian coarea formula for smooth functions, in the `[0,1]`-valued form used
by Mossel–Neeman:

`∫_{t∈(0,1]} Per_γ({u ≥ t}) dt ≤ ∫ ‖∇u‖ dγ`.
-/
theorem gaussian_coarea_contDiff_Ioc_le
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int : MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n)) :
    (∫ t in (Set.Ioc (0 : ℝ) 1), (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  let hstrictData : StrictCoareaIocInputs (n := n) u :=
    strictCoareaIocInputs_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact gaussian_coarea_contDiff_Ioc_le_of_strictInputs
    (n := n) (u := u) hu_meas hstrictData

/-- Lower bound in the Gaussian coarea formula for smooth `[0,1]`-valued functions:
`∫ ‖∇u‖ dγ ≤ ∫_{t∈(0,1]} Per_γ({u ≥ t}) dt`. -/
theorem gaussian_coarea_contDiff_Ioc_ge
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int : MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n)) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      (∫ t in (Set.Ioc (0 : ℝ) 1), (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) := by
  let hstrictData : StrictCoareaIocInputs (n := n) u :=
    strictCoareaIocInputs_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int
  exact gaussian_coarea_contDiff_Ioc_ge_of_strictInputs
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrictData

/-- Gaussian coarea formula for smooth `[0,1]`-valued functions with integrable gradient norm:
`∫_{t∈(0,1]} Per_γ({u ≥ t}) dt = ∫ ‖∇u‖ dγ`. -/
theorem gaussian_coarea_contDiff_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int : MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n)) :
    (∫ t in (Set.Ioc (0 : ℝ) 1), (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le (n := n)
      (u := u) (hu_meas := hu_meas) (hu_smooth := hu_smooth)
      (hu01 := hu01) (hu_int := hu_int)
  · exact gaussian_coarea_contDiff_Ioc_ge (n := n)
      (u := u) (hu_meas := hu_meas) (hu_smooth := hu_smooth)
      (hu01 := hu01) (hu_int := hu_int)

/-- Gaussian coarea formula over all levels `t ∈ ℝ`, for smooth `[0,1]`-valued functions, assuming
`Per_γ(univ) = 0` and integrability of the level-perimeter function. -/
theorem gaussian_coarea_contDiff
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (huniv : gaussianPerimeter (n := n) (Set.univ : Set (Fin n → ℝ)) = 0)
    (hper_int : MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal))
    (hu_int : MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i)) (gaussianPi n)) :
    (∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hIoc :
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
    gaussian_coarea_contDiff_Ioc (n := n)
      (u := u) (hu_meas := hu_meas) (hu_smooth := hu_smooth)
      (hu01 := hu01) (hu_int := hu_int)
  have hIoc_eq_all :
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
        ∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal :=
    integral_Ioc_gaussianPerimeter_superlevel_eq_integral_all
      (n := n) (u := u) hu01 huniv hper_int
  calc
    (∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
        (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) := by
          simpa using hIoc_eq_all.symm
    _ = ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := hIoc

/-- For `[0,1]`-valued `u` with `Per_γ(univ) = 0` and integrable level-perimeter function, the
coarea identity over all levels `t ∈ ℝ` implies the one over `t ∈ (0,1]`: the perimeter of
`{u ≥ t}` vanishes for `t ∉ (0,1]`. -/
lemma gaussian_coarea_contDiff_Ioc_of_unbounded
    (u : (Fin n → ℝ) → ℝ)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (huniv : gaussianPerimeter (n := n) (Set.univ : Set (Fin n → ℝ)) = 0)
    (hper_int : MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal))
    (hcoarea :
      (∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  calc
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
        ∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal :=
      integral_Ioc_gaussianPerimeter_superlevel_eq_integral_all
        (n := n) (u := u) hu01 huniv hper_int
    _ = ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := hcoarea

/-- Upper-bound version of `gaussian_coarea_contDiff_Ioc_of_unbounded`. -/
lemma gaussian_coarea_contDiff_Ioc_le_of_unbounded
    (u : (Fin n → ℝ) → ℝ)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (huniv : gaussianPerimeter (n := n) (Set.univ : Set (Fin n → ℝ)) = 0)
    (hper_int : MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal))
    (hcoarea_le :
      (∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  calc
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
        ∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal :=
      integral_Ioc_gaussianPerimeter_superlevel_eq_integral_all
        (n := n) (u := u) hu01 huniv hper_int
    _ ≤ ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := hcoarea_le

/-- Lower-bound version of `gaussian_coarea_contDiff_Ioc_of_unbounded`. -/
lemma gaussian_coarea_contDiff_Ioc_ge_of_unbounded
    (u : (Fin n → ℝ) → ℝ)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (huniv : gaussianPerimeter (n := n) (Set.univ : Set (Fin n → ℝ)) = 0)
    (hper_int : MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal))
    (hcoarea_ge :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
        (∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) := by
  calc
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
        (∫ t : ℝ, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) := hcoarea_ge
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) := by
          symm
          exact integral_Ioc_gaussianPerimeter_superlevel_eq_integral_all
            (n := n) (u := u) hu01 huniv hper_int

end

end Gaussian
