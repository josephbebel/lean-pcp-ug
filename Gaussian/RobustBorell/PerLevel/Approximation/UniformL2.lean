import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import Gaussian.RobustBorell.PerLevel.Approximation.SetDistance
import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.RobustBorell.Section6.SymmDiffSharpCore
import Gaussian.RobustBorell.Section6.SymmDiffSharpAdapters
import Gaussian.RobustBorell.PerLevel.Approximation.MeanMatching
import Gaussian.Halfspace.StrictNonstrict

/-!
# Section 6: strict-superlevel symmDiff from a uniform `L²` profile bound

This file contains a small but concrete piece of the Section 6 pipeline:

If, for each strict level `u ∈ (0,1)`, the strict-superlevel smooth-step approximants
`superlevelApprox f u k` are uniformly `L²(γ)`-close to the strict-halfspace smooth-step
approximants `halfspaceApprox a b k`, then the corresponding strict superlevel set `{f > u}`
is close in Gaussian symmetric difference to the strict halfspace `{⟨a,x⟩ > b}`.

The per-level comparison applies the limit theorem in
`Gaussian.RobustBorell.PerLevel.Approximation.SetDistance` at each level,
with the uniform `L²` profile bound as a hypothesis.
-/

namespace Gaussian

open RobustBorell
open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

/-!
## Mean-matched halfspace thresholds for smooth-step approximants

The correlated Poincaré inequality `poincare_gradient_correlated` (in the `L²` form used here)
expects equal Gaussian means. For the smooth-step approximants, we can always enforce this by
choosing a threshold `b(u,k)` so that

`E[halfspaceApprox a (b(u,k)) k] = E[superlevelApprox f u k]`

whenever the target mean lies in `(0,1)`.
-/

/-- A choice of threshold `b` with prescribed mean for the halfspace smooth-step approximant. -/
noncomputable def meanMatchedHalfspaceApproxThreshold
    (a : Fin n → ℝ) (k : ℕ) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) : ℝ :=
  Classical.choose (exists_b_halfspaceApprox_expectedValue_eq (n := n) (a := a) (k := k) (m := m) hm0 hm1)

lemma expectedValue_halfspaceApprox_meanMatchedHalfspaceApproxThreshold
    (a : Fin n → ℝ) (k : ℕ) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    expectedValue (n := n)
        (halfspaceApprox (n := n) a (meanMatchedHalfspaceApproxThreshold (n := n) a k m hm0 hm1) k) = m := by
  simpa [meanMatchedHalfspaceApproxThreshold] using
    (Classical.choose_spec
      (exists_b_halfspaceApprox_expectedValue_eq (n := n) (a := a) (k := k) (m := m) hm0 hm1))

/--
Derive the uniform `L²` profile bound (`hL2_profile`) from a uniform bound on the correlated
gradient-difference energy, using the paper-faithful Poincaré consequence.

This is the direct “energy input ⇒ `L²`” step (no coarea, no BV limits).
-/
theorem uniform_L2_profile_of_uniform_gradDiffEnergy_profile
    (f : Rn(n) → ℝ)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' f x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 : ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) f u k) 2 (gaussianPi n))
    (hw_L2 : ∀ k : ℕ, MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) f u k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hmean :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        expectedValue (n := n) (superlevelApprox (n := n) f u k) =
          expectedValue (n := n) (halfspaceApprox (n := n) a b k))
    (hEnergy :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
            gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤ energy u) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ k : ℕ,
        (∫ x : Rn(n),
            (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
            ∂gaussianPi n) ≤
          (1 / (1 - ρ)) * energy u := by
  intro u hu k
  -- First get the `expectedValue` (`L²`) inequality from Poincaré.
  have hL2_ev :
      expectedValue (n := n)
          (fun x => (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) :=
    l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
      (n := n) (u := f) (t := u) (k := k) (a := a) (b := b) (ρ := ρ) (hρ := hρ)
      (hu_smooth := hf_smooth) (hu_grad_growth := hf_grad_growth)
      (hv_L2 := hv_L2 u k) (hw_L2 := hw_L2 k)
      (hgradv_L2 := fun i => hgradv_L2 u k i) (hgradw_L2 := fun i => hgradw_L2 k i)
      (hmean := hmean u hu k)
  have hL2 :
      (∫ x : Rn(n),
          (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
          ∂gaussianPi n) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) := by
    simpa [expectedValue, gaussianMean] using hL2_ev
  -- Now apply the uniform energy bound.
  have hcoef : 0 ≤ (1 / (1 - ρ)) := by
    have : 0 < (1 - ρ) := by linarith [hρ.2]
    exact one_div_nonneg.2 this.le
  have hmul :
      (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤
        (1 / (1 - ρ)) * energy u := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hEnergy u hu k) hcoef
  exact le_trans hL2 hmul

/--
Uniform `L²` profile bound *without* assuming mean matching.

This is the same “energy input ⇒ `L²`” step as
`uniform_L2_profile_of_uniform_gradDiffEnergy_profile`, but it uses the mean-mismatch Poincaré
consequence. The output includes an explicit mean-difference term, which can later be eliminated
by choosing a mean-matched halfspace threshold (as done in
`uniform_L2_profile_of_uniform_gradDiffEnergy_profile_meanMatchedThreshold`).
-/
theorem uniform_L2_profile_of_uniform_gradDiffEnergy_profile_add_meanDiff_sq
    (f : Rn(n) → ℝ)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' f x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 : ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) f u k) 2 (gaussianPi n))
    (hw_L2 : ∀ k : ℕ, MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) f u k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hEnergy :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
            gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤ energy u) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ k : ℕ,
        (∫ x : Rn(n),
            (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
            ∂gaussianPi n) ≤
          (2 / (1 - ρ)) * energy u +
            2 * (expectedValue (n := n) (superlevelApprox (n := n) f u k) -
                  expectedValue (n := n) (halfspaceApprox (n := n) a b k)) ^ 2 := by
  intro u hu k
  have hL2_ev :
      expectedValue (n := n)
          (fun x => (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2) ≤
        (2 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i,
              (gradient' (superlevelApprox (n := n) f u k) x i -
                gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) +
          2 * (expectedValue (n := n) (superlevelApprox (n := n) f u k) -
                expectedValue (n := n) (halfspaceApprox (n := n) a b k)) ^ 2 :=
    l2dist_sq_le_two_div_one_sub_rho_mul_gradDiffEnergy_add_two_meanDiff_sq_superlevelApprox_halfspaceApprox
      (n := n) (u := f) (t := u) (k := k) (a := a) (b := b) (ρ := ρ) (hρ := hρ)
      (hu_smooth := hf_smooth) (hu_grad_growth := hf_grad_growth)
      (hv_L2 := hv_L2 u k) (hw_L2 := hw_L2 k)
      (hgradv_L2 := fun i => hgradv_L2 u k i) (hgradw_L2 := fun i => hgradw_L2 k i)
  have hL2 :
      (∫ x : Rn(n),
          (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
          ∂gaussianPi n) ≤
        (2 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i,
              (gradient' (superlevelApprox (n := n) f u k) x i -
                gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) +
          2 * (expectedValue (n := n) (superlevelApprox (n := n) f u k) -
                expectedValue (n := n) (halfspaceApprox (n := n) a b k)) ^ 2 := by
    simpa [expectedValue, gaussianMean] using hL2_ev
  -- Apply the uniform energy bound on the first term.
  have hcoef : 0 ≤ (2 / (1 - ρ)) := by
    have : 0 < (1 - ρ) := by linarith [hρ.2]
    exact div_nonneg (by norm_num) this.le
  have hmul :
      (2 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤
        (2 / (1 - ρ)) * energy u := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hEnergy u hu k) hcoef
  -- Finish by monotonicity of addition.
  have hadd :
      (2 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i,
              (gradient' (superlevelApprox (n := n) f u k) x i -
                gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) +
          2 * (expectedValue (n := n) (superlevelApprox (n := n) f u k) -
                expectedValue (n := n) (halfspaceApprox (n := n) a b k)) ^ 2 ≤
        (2 / (1 - ρ)) * energy u +
          2 * (expectedValue (n := n) (superlevelApprox (n := n) f u k) -
                expectedValue (n := n) (halfspaceApprox (n := n) a b k)) ^ 2 := by
    -- `add_le_add_right` produces the inequality with the summands possibly swapped.
    simpa [add_assoc, add_left_comm, add_comm] using
      (add_le_add_right hmul
        (2 * (expectedValue (n := n) (superlevelApprox (n := n) f u k) -
              expectedValue (n := n) (halfspaceApprox (n := n) a b k)) ^ 2))
  exact le_trans hL2 hadd

/--
Uniform `L²` profile bound where the halfspace thresholds are chosen by mean matching against
the strict-superlevel smooth-step approximants.

This is the exact “derive `hL2_profile` from energy inputs” step used in the borell.tex
smooth-step approximation route: the mean-matching requirement is discharged by the
construction `meanMatchedHalfspaceApproxThreshold`.
-/
theorem uniform_L2_profile_of_uniform_gradDiffEnergy_profile_meanMatchedThreshold
    (f : Rn(n) → ℝ)
    (a : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' f x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) f u k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) f u k) x i) 2 (gaussianPi n))
    (hmean_strict :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        0 < expectedValue (n := n) (superlevelApprox (n := n) f u k) ∧
          expectedValue (n := n) (superlevelApprox (n := n) f u k) < 1)
    (hw_L2 :
      ∀ u : ℝ, ∀ hu : u ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
        MeasureTheory.MemLp
          (halfspaceApprox (n := n) a
              (meanMatchedHalfspaceApproxThreshold (n := n) a k
                (expectedValue (n := n) (superlevelApprox (n := n) f u k))
                (hmean_strict u hu k).1 (hmean_strict u hu k).2)
            k) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ u : ℝ, ∀ hu : u ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp
          (fun x =>
            gradient'
              (halfspaceApprox (n := n) a
                (meanMatchedHalfspaceApproxThreshold (n := n) a k
                  (expectedValue (n := n) (superlevelApprox (n := n) f u k))
                  (hmean_strict u hu k).1 (hmean_strict u hu k).2)
                k) x i) 2 (gaussianPi n))
    (hEnergy :
      ∀ u : ℝ, ∀ hu : u ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient'
                (halfspaceApprox (n := n) a
                  (meanMatchedHalfspaceApproxThreshold (n := n) a k
                    (expectedValue (n := n) (superlevelApprox (n := n) f u k))
                    (hmean_strict u hu k).1 (hmean_strict u hu k).2)
                  k) y i) ^ 2) ≤ energy u) :
    ∀ u : ℝ, ∀ hu : u ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ,
        (∫ x : Rn(n),
            (superlevelApprox (n := n) f u k x -
                halfspaceApprox (n := n) a
                  (meanMatchedHalfspaceApproxThreshold (n := n) a k
                    (expectedValue (n := n) (superlevelApprox (n := n) f u k))
                    (hmean_strict u hu k).1 (hmean_strict u hu k).2)
                  k x) ^ 2
            ∂gaussianPi n) ≤
          (1 / (1 - ρ)) * energy u := by
  intro u hu k
  have hm0 : 0 < expectedValue (n := n) (superlevelApprox (n := n) f u k) :=
    (hmean_strict u hu k).1
  have hm1 : expectedValue (n := n) (superlevelApprox (n := n) f u k) < 1 :=
    (hmean_strict u hu k).2
  let b' : ℝ :=
    meanMatchedHalfspaceApproxThreshold (n := n) a k
      (expectedValue (n := n) (superlevelApprox (n := n) f u k)) hm0 hm1
  have hb' :
      expectedValue (n := n) (halfspaceApprox (n := n) a b' k) =
        expectedValue (n := n) (superlevelApprox (n := n) f u k) := by
    simpa [b'] using
      (expectedValue_halfspaceApprox_meanMatchedHalfspaceApproxThreshold (n := n)
        (a := a) (k := k) (m := expectedValue (n := n) (superlevelApprox (n := n) f u k)) hm0 hm1)
  have hmean :
      expectedValue (n := n) (superlevelApprox (n := n) f u k) =
        expectedValue (n := n) (halfspaceApprox (n := n) a b' k) := by
    simp [hb']
  have hL2_ev :
      expectedValue (n := n)
          (fun x =>
            (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b' k x) ^ 2) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a b' k) y i) ^ 2) :=
    l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
      (n := n) (u := f) (t := u) (k := k) (a := a) (b := b') (ρ := ρ) (hρ := hρ)
      (hu_smooth := hf_smooth) (hu_grad_growth := hf_grad_growth)
      (hv_L2 := hv_L2 u k)
      (hw_L2 := by simpa [b'] using hw_L2 u hu k)
      (hgradv_L2 := fun i => hgradv_L2 u k i)
      (hgradw_L2 := fun i => by simpa [b'] using hgradw_L2 u hu k i)
      (hmean := hmean)
  have hL2 :
      (∫ x : Rn(n),
          (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b' k x) ^ 2
          ∂gaussianPi n) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a b' k) y i) ^ 2) := by
    simpa [expectedValue, gaussianMean] using hL2_ev
  have hcoef : 0 ≤ (1 / (1 - ρ)) := by
    have : 0 < 1 - ρ := by linarith [hρ.2]
    exact one_div_nonneg.2 this.le
  have hmul :
      (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a b' k) y i) ^ 2) ≤
        (1 / (1 - ρ)) * energy u := by
    -- Rewrite the energy hypothesis in terms of the chosen `b'`.
    have hE' :
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient'
                (halfspaceApprox (n := n) a b' k) y i) ^ 2) ≤ energy u := by
      simpa [b'] using hEnergy u hu k
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hE' hcoef
  have : (∫ x : Rn(n),
          (superlevelApprox (n := n) f u k x -
              halfspaceApprox (n := n) a
                (meanMatchedHalfspaceApproxThreshold (n := n) a k
                  (expectedValue (n := n) (superlevelApprox (n := n) f u k))
                  (hmean_strict u hu k).1 (hmean_strict u hu k).2)
                k x) ^ 2
          ∂gaussianPi n) ≤ (1 / (1 - ρ)) * energy u := by
    -- This is exactly the previous inequality, just rewriting `b'`.
    simpa [b'] using le_trans hL2 hmul
  exact this

/--
Variant of `uniform_L2_profile_of_uniform_gradDiffEnergy_profile` where the halfspace threshold is
allowed to depend on the level `u` and the smooth-step index `k`.

This matches the borell.tex per-level route, where one compares each strict level `{f > u}` to a
mean-matched halfspace with a (generally) level-dependent threshold.
-/
theorem uniform_L2_profile_of_uniform_gradDiffEnergy_profile_with_threshold
    (f : Rn(n) → ℝ)
    (a : Fin n → ℝ) (b : ℝ → ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' f x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 : ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) f u k) 2 (gaussianPi n))
    (hw_L2 : ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (halfspaceApprox (n := n) a (b u k) k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) f u k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a (b u k) k) x i) 2 (gaussianPi n))
    (hmean :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        expectedValue (n := n) (superlevelApprox (n := n) f u k) =
          expectedValue (n := n) (halfspaceApprox (n := n) a (b u k) k))
    (hEnergy :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
            gradient' (halfspaceApprox (n := n) a (b u k) k) y i) ^ 2) ≤ energy u) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ k : ℕ,
        (∫ x : Rn(n),
            (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a (b u k) k x) ^ 2
            ∂gaussianPi n) ≤
          (1 / (1 - ρ)) * energy u := by
  intro u hu k
  -- First get the `expectedValue` (`L²`) inequality from Poincaré at this level/`k`.
  have hL2_ev :
      expectedValue (n := n)
          (fun x =>
            (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a (b u k) k x) ^ 2) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a (b u k) k) y i) ^ 2) :=
    l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
      (n := n) (u := f) (t := u) (k := k) (a := a) (b := b u k) (ρ := ρ) (hρ := hρ)
      (hu_smooth := hf_smooth) (hu_grad_growth := hf_grad_growth)
      (hv_L2 := hv_L2 u k) (hw_L2 := hw_L2 u k)
      (hgradv_L2 := fun i => hgradv_L2 u k i) (hgradw_L2 := fun i => hgradw_L2 u k i)
      (hmean := hmean u hu k)
  have hL2 :
      (∫ x : Rn(n),
          (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a (b u k) k x) ^ 2
          ∂gaussianPi n) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a (b u k) k) y i) ^ 2) := by
    simpa [expectedValue, gaussianMean] using hL2_ev
  -- Now apply the uniform energy bound.
  have hcoef : 0 ≤ (1 / (1 - ρ)) := by
    have : 0 < (1 - ρ) := by linarith [hρ.2]
    exact one_div_nonneg.2 this.le
  have hmul :
      (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) f u k) x i -
              gradient' (halfspaceApprox (n := n) a (b u k) k) y i) ^ 2) ≤
        (1 / (1 - ρ)) * energy u := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hEnergy u hu k) hcoef
  exact le_trans hL2 hmul

/--
Per-level strict-superlevel symmDiff bound from a uniform `L²` profile bound on smooth-step
approximants.

This is a direct specialization of
`gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_bound`.
-/
theorem gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_profile
    (f : Rn(n) → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : ρ < 1)
    (energy : ℝ → ℝ)
    (hL2_profile :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ k : ℕ,
          (∫ x : Rn(n),
              (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
              ∂gaussianPi n) ≤
            (1 / (1 - ρ)) * energy u) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
    gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
        (8 / (1 - ρ)) * energy u := by
  intro u hu
  -- Apply the strict-level lemma at the fixed threshold `t := u`.
  exact
    gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_bound (n := n)
      (u := f) (t := u) (hu_smooth := hf_smooth)
      (a := a) (b := b) (ρ := ρ) (hρ := hρ)
      (energy := energy u) (hL2 := hL2_profile u hu)

/--
Integrated strict-superlevel symmDiff bound from a uniform `L²` profile bound.

This is the natural “S6-SD-1 → S6-SD-2” style step: once a pointwise-in-level symmDiff estimate
is available, integrate it over `u ∈ (0,1]`.
-/
theorem integral_gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_profile
    (f : Rn(n) → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : ρ < 1)
    (energy : ℝ → ℝ)
    (henergy_int :
      MeasureTheory.IntegrableOn energy (Set.Ioc (0 : ℝ) 1))
    (hL2_profile :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ k : ℕ,
          (∫ x : Rn(n),
              (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
              ∂gaussianPi n) ≤
            (1 / (1 - ρ)) * energy u) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})) ≤
      (8 / (1 - ρ)) * (∫ u in Set.Ioc (0 : ℝ) 1, energy u) := by
  classical
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hpoint :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        gaussianMeasure' n
            (symmDiff (superlevelSet (n := n) f u)
              {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
          (8 / (1 - ρ)) * energy u :=
    gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_profile (n := n)
      (f := f) (hf_smooth := hf_smooth) (a := a) (b := b) (ρ := ρ) (hρ := hρ)
      (energy := energy) (hL2_profile := hL2_profile)
  -- Upgrade `Ioo` pointwise to an `AE` inequality on `Ioc` (endpoints are measure-zero).
  have hae :
      (fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})) ≤ᵐ[
          μ]
        (fun u : ℝ => (8 / (1 - ρ)) * energy u) :=
    section6_ae_of_pointwise_Ioo
      (lhs := fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}))
      (rhs := fun u : ℝ => (8 / (1 - ρ)) * energy u)
      (hpoint := hpoint)
  -- Integrate the AE inequality.
  have hlhs_int :
      MeasureTheory.Integrable
        (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (superlevelSet (n := n) f u)
              {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})) μ := by
    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    have hB_meas : MeasurableSet ({x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) := by
      have hcont : Continuous fun x : Rn(n) => (∑ i : Fin n, a i * x i) := by
        simpa using
          (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
            (fun i _ => (continuous_const.mul (continuous_apply i))))
      simpa [gt_iff_lt] using (isOpen_lt continuous_const hcont).measurableSet
    have hmeas :
        Measurable (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (superlevelSet (n := n) f u)
              {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})) :=
      measurable_perlevel_gaussianMeasure'_symmDiff_superlevelSet (n := n)
        (f := f) hf_meas ({x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) hB_meas
    -- Bounded by `1` everywhere.
    have hbound : ∀ᵐ u ∂μ,
        |gaussianMeasure' n
            (symmDiff (superlevelSet (n := n) f u)
              {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})| ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall ?_
      intro u
      have hnonneg :
          0 ≤ gaussianMeasure' n
              (symmDiff (superlevelSet (n := n) f u)
                {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) :=
        gaussianMeasure'_nonneg (n := n)
          (A := symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})
      have hle :
          gaussianMeasure' n
              (symmDiff (superlevelSet (n := n) f u)
                {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤ 1 :=
        gaussianMeasure'_le_one (n := n)
          (A := symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})
      simpa [abs_of_nonneg hnonneg] using hle
    -- Use the finite-measure bounded-integrability helper.
    refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
      (g := fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}))
      (C := (1 : ℝ))
      (hg_meas := hmeas.aestronglyMeasurable) (hg_bound := hbound)
  have hrhs_int :
      MeasureTheory.Integrable (fun u : ℝ => (8 / (1 - ρ)) * energy u) μ := by
    -- `IntegrableOn` is definitional `Integrable` on the restricted measure.
    simpa [μ, MeasureTheory.IntegrableOn] using (henergy_int.const_mul (8 / (1 - ρ)))
  have hmono :=
    MeasureTheory.integral_mono_ae (μ := μ) hlhs_int hrhs_int hae
  -- Rewrite the RHS integral and factor out constants.
  have hmul :
      (∫ u in Set.Ioc (0 : ℝ) 1, (8 / (1 - ρ)) * energy u ∂MeasureTheory.volume) =
        (8 / (1 - ρ)) * (∫ u in Set.Ioc (0 : ℝ) 1, energy u ∂MeasureTheory.volume) := by
    simpa [mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
        (r := (8 / (1 - ρ))) (f := energy))
  -- `hmono` is for the restricted measure `μ`; rewrite it as a set integral.
  have hmono' :
      (∫ u in Set.Ioc (0 : ℝ) 1,
            gaussianMeasure' n
              (symmDiff (superlevelSet (n := n) f u) {x : Rn(n) | b < ∑ i : Fin n, a i * x i})
            ∂MeasureTheory.volume) ≤
          ∫ u in Set.Ioc (0 : ℝ) 1, (8 / (1 - ρ)) * energy u ∂MeasureTheory.volume := by
    simpa [μ] using hmono
  simpa [hmul] using hmono'

/--
Per-level strict-superlevel symmDiff bound directly from a uniform correlated gradient-difference
energy profile, via the derived uniform `L²` profile.
-/
theorem gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_gradDiffEnergy_profile
    (f : Rn(n) → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' f x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ → ℝ)
    (hv_L2 : ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) f u k) 2 (gaussianPi n))
    (hw_L2 : ∀ k : ℕ, MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) f u k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hmean :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        expectedValue (n := n) (superlevelApprox (n := n) f u k) =
          expectedValue (n := n) (halfspaceApprox (n := n) a b k))
    (hEnergy :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
            gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤ energy u) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
        (8 / (1 - ρ)) * energy u := by
  intro u hu
  have hL2_profile :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ k : ℕ,
          (∫ x : Rn(n),
              (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
              ∂gaussianPi n) ≤
            (1 / (1 - ρ)) * energy u :=
    uniform_L2_profile_of_uniform_gradDiffEnergy_profile (n := n)
      (f := f) (a := a) (b := b) (ρ := ρ) (hρ := hρ) (energy := energy)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hv_L2 := hv_L2) (hw_L2 := hw_L2) (hgradv_L2 := hgradv_L2) (hgradw_L2 := hgradw_L2)
      (hmean := hmean) (hEnergy := hEnergy)
  exact gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_profile (n := n)
    (f := f) (hf_smooth := hf_smooth) (a := a) (b := b) (ρ := ρ) (hρ := hρ.2)
    (energy := energy) (hL2_profile := fun u hu => hL2_profile u hu)
    u hu

/--
Integrated strict-superlevel symmDiff bound directly from a uniform correlated gradient-difference
energy profile.
-/
theorem integral_gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_gradDiffEnergy_profile
    (f : Rn(n) → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' f x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ → ℝ)
    (henergy_int :
      MeasureTheory.IntegrableOn energy (Set.Ioc (0 : ℝ) 1))
    (hv_L2 : ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) f u k) 2 (gaussianPi n))
    (hw_L2 : ∀ k : ℕ, MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) f u k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hmean :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        expectedValue (n := n) (superlevelApprox (n := n) f u k) =
          expectedValue (n := n) (halfspaceApprox (n := n) a b k))
    (hEnergy :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
            gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤ energy u) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b})) ≤
      (8 / (1 - ρ)) * (∫ u in Set.Ioc (0 : ℝ) 1, energy u) := by
  have hL2_profile :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ k : ℕ,
          (∫ x : Rn(n),
              (superlevelApprox (n := n) f u k x - halfspaceApprox (n := n) a b k x) ^ 2
              ∂gaussianPi n) ≤
            (1 / (1 - ρ)) * energy u :=
    uniform_L2_profile_of_uniform_gradDiffEnergy_profile (n := n)
      (f := f) (a := a) (b := b) (ρ := ρ) (hρ := hρ) (energy := energy)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hv_L2 := hv_L2) (hw_L2 := hw_L2) (hgradv_L2 := hgradv_L2) (hgradw_L2 := hgradw_L2)
      (hmean := hmean) (hEnergy := hEnergy)
  exact integral_gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_profile (n := n)
    (f := f) (hf_smooth := hf_smooth) (a := a) (b := b) (ρ := ρ) (hρ := hρ.2)
    (energy := energy) (henergy_int := henergy_int)
    (hL2_profile := fun u hu => hL2_profile u hu)

/--
Pointwise strict-superlevel symmDiff bound against the **non-strict** halfspace `{⟨a,x⟩ ≥ b}`,
obtained from the strict-halfspace bound by the Gaussian hyperplane-null fact.
-/
theorem gaussianMeasure'_symmDiff_superlevelSet_halfspace_nonstrict_le_of_uniform_gradDiffEnergy_profile
    (f : Rn(n) → ℝ)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' f x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ → ℝ)
    (hv_L2 : ∀ u : ℝ, ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) f u k) 2 (gaussianPi n))
    (hw_L2 : ∀ k : ℕ, MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) f u k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hmean :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        expectedValue (n := n) (superlevelApprox (n := n) f u k) =
          expectedValue (n := n) (halfspaceApprox (n := n) a b k))
    (hEnergy :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) f u k) x i -
            gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤ energy u) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      gaussianMeasure' n
          (symmDiff (superlevelSet (n := n) f u) (nonStrictHalfspace (n := n) a b)) ≤
        (8 / (1 - ρ)) * energy u := by
  intro u hu
  have hstrict :=
    gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_gradDiffEnergy_profile (n := n)
      (f := f) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (a := a) (b := b) (ρ := ρ) (hρ := hρ)
      (energy := energy)
      (hv_L2 := hv_L2) (hw_L2 := hw_L2) (hgradv_L2 := hgradv_L2) (hgradw_L2 := hgradw_L2)
      (hmean := hmean) (hEnergy := hEnergy)
      u hu
  -- Transfer from strict to non-strict halfspace.
  have hle :=
    gaussianMeasure'_symmDiff_le_of_symmDiff_strictHalfspace_nonStrictHalfspace_eq_zero (n := n)
      (A := superlevelSet (n := n) f u) (a := a) (b := b) ha
  -- Note: `strictHalfspace` is exactly the `{⟨a,x⟩ > b}` set.
  simpa [strictHalfspace, nonStrictHalfspace] using (hle.trans hstrict)


end BV

end

end Gaussian
