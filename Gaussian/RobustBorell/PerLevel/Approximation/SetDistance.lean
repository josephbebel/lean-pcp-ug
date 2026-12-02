import Gaussian.RobustBorell.PerLevel.Approximation.ApproximantDistance
import Gaussian.RobustBorell.PerLevel.Approximation.Concrete

/-!
# Strict-level symmDiff bound from the concrete approximant inequality (no wrappers)

This file proves the genuine “limit-from-approximants” inequality needed in the Section 6
GMT pipeline:

`γ({u > t} △ H) ≤ (8/(1-ρ)) * energy`

assuming a uniform `L²` bound relating the smooth step approximants of `{u > t}` to the
halfspace approximants.

This is the core strict-level theorem shape produced by the concrete approximation package and
is meant to be consumed directly by the Section 6 chain.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

theorem gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_L2_bound
    (u : Rn(n) → ℝ) (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : ρ < 1)
    (energy : ℝ)
    (hL2 :
      ∀ k : ℕ,
        (∫ x : Rn(n),
            (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2
            ∂gaussianPi n) ≤
          (1 / (1 - ρ)) * energy) :
    gaussianMeasure' n
        (symmDiff (superlevelSet (n := n) u t)
          {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
      (8 / (1 - ρ)) * energy := by
  classical
  -- Let `A = {u > t}`, `Aseq k = {superlevelApprox ≥ 1/2}`, `H = {<a,x> > b}`.
  let A : Set (Rn(n)) := superlevelSet (n := n) u t
  let Aseq : ℕ → Set (Rn(n)) := fun k : ℕ => superlevelApproxSet (n := n) u t k
  let H : Set (Rn(n)) := {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}

  have htendAA :
      Tendsto (fun k : ℕ => gaussianMeasure' n (symmDiff (Aseq k) A))
        atTop (nhds (0 : ℝ)) := by
    simpa [Aseq, A] using
      tendsto_gaussianMeasure'_symmDiff_superlevelApproxSet_superlevelSet
        (n := n) (u := u) (t := t) hu_smooth

  -- Use a quantitative triangle inequality:
  -- `μ(A △ H) ≤ μ(A △ Aseq K) + μ(Aseq K △ H)`.
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := by nlinarith

  have hAA_ev :
      ∀ᶠ k : ℕ in atTop, gaussianMeasure' n (symmDiff (Aseq k) A) < ε / 2 := by
    have hmem : Set.Iio (ε / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds hε2
    simpa [Filter.eventually_map] using (htendAA hmem)

  have hAH_ev :
      ∀ᶠ k : ℕ in atTop,
        gaussianMeasure' n (symmDiff (Aseq k) H) ≤ (8 / (1 - ρ)) * energy + ε / 2 := by
    have := eventually_gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le
      (n := n) (u := u) (t := t) (hu_smooth := hu_smooth)
      (a := a) (b := b) (ρ := ρ) (hρ := hρ) (energy := energy)
      (hL2 := hL2) (ε := ε / 2) hε2
    simpa [Aseq, H] using this

  rcases (Filter.eventually_atTop.1 (hAA_ev.and hAH_ev)) with ⟨K, hK⟩
  have hAAK : gaussianMeasure' n (symmDiff (Aseq K) A) < ε / 2 := (hK K le_rfl).1
  have hAHK :
      gaussianMeasure' n (symmDiff (Aseq K) H) ≤ (8 / (1 - ρ)) * energy + ε / 2 :=
    (hK K le_rfl).2

  have htri :
      gaussianMeasure' n (symmDiff A H) ≤
        gaussianMeasure' n (symmDiff A (Aseq K)) + gaussianMeasure' n (symmDiff (Aseq K) H) := by
    exact gaussianMeasure'_symmDiff_le_add (n := n) A (Aseq K) H

  have hAAK' : gaussianMeasure' n (symmDiff A (Aseq K)) ≤ ε / 2 := by
    -- use commutativity and weaken `<` to `≤`
    have : gaussianMeasure' n (symmDiff A (Aseq K)) = gaussianMeasure' n (symmDiff (Aseq K) A) := by
      simp [symmDiff_comm]
    simpa [this] using le_of_lt hAAK

  have hmain :
      gaussianMeasure' n (symmDiff A H) ≤ (8 / (1 - ρ)) * energy + ε := by
    have hsum : gaussianMeasure' n (symmDiff A (Aseq K)) + gaussianMeasure' n (symmDiff (Aseq K) H) ≤
        (ε / 2) + ((8 / (1 - ρ)) * energy + ε / 2) := by
      exact add_le_add hAAK' hAHK
    have : gaussianMeasure' n (symmDiff A H) ≤ (ε / 2) + ((8 / (1 - ρ)) * energy + ε / 2) := by
      exact le_trans htri hsum
    -- simplify RHS
    have : gaussianMeasure' n (symmDiff A H) ≤ (8 / (1 - ρ)) * energy + ε := by
      nlinarith
    exact this

  -- Unfold the abbreviations back to the displayed statement.
  simpa [A, H] using hmain

theorem gaussianMeasure'_symmDiff_superlevelSet_halfspace_strict_le_of_uniform_gradDiffEnergy_bound
    (u : Rn(n) → ℝ) (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (energy : ℝ)
    (hv_L2 : ∀ k : ℕ, MeasureTheory.MemLp (superlevelApprox (n := n) u t k) 2 (gaussianPi n))
    (hw_L2 : ∀ k : ℕ, MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) u t k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hmean :
      ∀ k : ℕ,
        expectedValue (n := n) (superlevelApprox (n := n) u t k) =
          expectedValue (n := n) (halfspaceApprox (n := n) a b k))
    (hEnergy :
      ∀ k : ℕ,
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) u t k) x i -
            gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤ energy) :
    gaussianMeasure' n
        (symmDiff (superlevelSet (n := n) u t)
          {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
      (8 / (1 - ρ)) * energy := by
  classical
  have hρ' : ρ < 1 := hρ.2
  -- Let `A = {u > t}`, `Aseq k = {superlevelApprox ≥ 1/2}`, `H = {<a,x> > b}`.
  let A : Set (Rn(n)) := superlevelSet (n := n) u t
  let Aseq : ℕ → Set (Rn(n)) := fun k : ℕ => superlevelApproxSet (n := n) u t k
  let H : Set (Rn(n)) := {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}

  have htendAA :
      Tendsto (fun k : ℕ => gaussianMeasure' n (symmDiff (Aseq k) A))
        atTop (nhds (0 : ℝ)) := by
    simpa [Aseq, A] using
      tendsto_gaussianMeasure'_symmDiff_superlevelApproxSet_superlevelSet
        (n := n) (u := u) (t := t) hu_smooth

  -- Use a quantitative triangle inequality:
  -- `μ(A △ H) ≤ μ(A △ Aseq K) + μ(Aseq K △ H)`.
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := by nlinarith

  have hAA_ev :
      ∀ᶠ k : ℕ in atTop, gaussianMeasure' n (symmDiff (Aseq k) A) < ε / 2 := by
    have hmem : Set.Iio (ε / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds hε2
    simpa [Filter.eventually_map] using (htendAA hmem)

  have hAH_ev :
      ∀ᶠ k : ℕ in atTop,
        gaussianMeasure' n (symmDiff (Aseq k) H) ≤ (8 / (1 - ρ)) * energy + ε / 2 := by
    -- First drive the halfspace `L²` error to `0`, then apply the finite-`k` inequality.
    have hε16 : 0 < ε / 16 := by nlinarith
    have hev0 :
        ∀ᶠ k : ℕ in atTop,
          (∫ x : Rn(n),
              (halfspaceApprox (n := n) a b k x -
                  gaussianIndicator (n := n) H x) ^ 2
              ∂gaussianPi n) ≤ ε / 16 :=
      eventually_integral_sq_halfspaceApprox_sub_indicator_strict_le (n := n) a b (ε := ε / 16) hε16
    refine (hev0.mono ?_)
    intro k hk0
    have hk_main :=
      gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le_of_gradDiffEnergy
        (n := n) (u := u) (t := t) (k := k) (hu_smooth := hu_smooth) (hu_grad_growth := hu_grad_growth)
        (a := a) (b := b) (ρ := ρ) (hρ := hρ)
        (hv_L2 := hv_L2 k) (hw_L2 := hw_L2 k)
        (hgradv_L2 := fun i => hgradv_L2 k i) (hgradw_L2 := fun i => hgradw_L2 k i)
        (hmean := hmean k)
    have hmain_le :
        (8 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i,
              (gradient' (superlevelApprox (n := n) u t k) x i -
                gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) ≤
          (8 / (1 - ρ)) * energy := by
      have hcoef : 0 ≤ (8 / (1 - ρ)) := by
        have : 0 < 1 - ρ := by linarith
        exact (div_nonneg (by norm_num) this.le)
      exact mul_le_mul_of_nonneg_left (hEnergy k) hcoef
    have herr :
        8 *
            (∫ x : Rn(n),
              (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2
              ∂gaussianPi n) ≤ ε / 2 := by
      have h8 : (0 : ℝ) ≤ 8 := by norm_num
      have hmul :
          (8 : ℝ) *
              (∫ x : Rn(n),
                (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2
                ∂gaussianPi n) ≤
            (8 : ℝ) * (ε / 16) :=
        mul_le_mul_of_nonneg_left hk0 h8
      -- `8 * (ε/16) = ε/2`
      have : (8 : ℝ) * (ε / 16) = ε / 2 := by ring_nf
      simpa [this] using hmul
    have hk' :
        (8 / (1 - ρ)) *
              gaussianExpectation ρ (fun x y => ∑ i,
                (gradient' (superlevelApprox (n := n) u t k) x i -
                  gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) +
            8 *
              (∫ x : Rn(n),
                (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2
                ∂gaussianPi n) ≤
          (8 / (1 - ρ)) * energy + ε / 2 := by
      exact add_le_add hmain_le herr
    exact le_trans hk_main hk'

  rcases (Filter.eventually_atTop.1 (hAA_ev.and hAH_ev)) with ⟨K, hK⟩
  have hAAK : gaussianMeasure' n (symmDiff (Aseq K) A) < ε / 2 := (hK K le_rfl).1
  have hAHK :
      gaussianMeasure' n (symmDiff (Aseq K) H) ≤ (8 / (1 - ρ)) * energy + ε / 2 :=
    (hK K le_rfl).2

  have htri :
      gaussianMeasure' n (symmDiff A H) ≤
        gaussianMeasure' n (symmDiff A (Aseq K)) + gaussianMeasure' n (symmDiff (Aseq K) H) := by
    exact gaussianMeasure'_symmDiff_le_add (n := n) A (Aseq K) H

  have hAAK' : gaussianMeasure' n (symmDiff A (Aseq K)) ≤ ε / 2 := by
    have : gaussianMeasure' n (symmDiff A (Aseq K)) = gaussianMeasure' n (symmDiff (Aseq K) A) := by
      simp [symmDiff_comm]
    simpa [this] using le_of_lt hAAK

  have hmain :
      gaussianMeasure' n (symmDiff A H) ≤ (8 / (1 - ρ)) * energy + ε := by
    have hsum :
        gaussianMeasure' n (symmDiff A (Aseq K)) + gaussianMeasure' n (symmDiff (Aseq K) H) ≤
          (ε / 2) + ((8 / (1 - ρ)) * energy + ε / 2) := by
      exact add_le_add hAAK' hAHK
    have : gaussianMeasure' n (symmDiff A H) ≤ (ε / 2) + ((8 / (1 - ρ)) * energy + ε / 2) := by
      exact le_trans htri hsum
    have : gaussianMeasure' n (symmDiff A H) ≤ (8 / (1 - ρ)) * energy + ε := by
      nlinarith
    exact this

  simpa [A, H] using hmain

end BV

end

end Gaussian
