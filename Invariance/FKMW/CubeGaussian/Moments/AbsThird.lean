import Invariance.FKMW.CubeGaussian.RhsFactorization

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Distributions.Gaussian.Real
open Finset

/-!
# Third absolute moments of the swapped coordinate

Third absolute moments of the coordinate swapped in one step of the cube-to-Gaussian Lindeberg
replacement. `Invariance.FKMW.CubeGaussian.Moments.ReplaceOn` computes the means and variances;
this file gives the third absolute moment bounds used to bound the Lindeberg right-hand side: the
closed form `E|stdBool|^3 = ((1-p)² + p²)/√(p(1-p))` and, for `k ∉ s`,
`E|Z_k|^3 + E|Z'_k|^3 ≤ E|stdBool|^3 + 3` (`integral_abs_pow_three_replaceOn_add_le`).

The Gaussian constant is kept coarse (`≤ 3`), using the bound available in the Gaussian library.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

/-! ### Closed form for `E[|stdBool|^3]` -/

/-- The third absolute moment `((1-p)² + p²)/√(p(1-p))` of a standardized Bernoulli(`p`)
variable. -/
noncomputable def stdBoolAbsThirdMoment (p0 : ℝ) : ℝ :=
  ((1 - p0) ^ 2 + p0 ^ 2) / Real.sqrt (p0 * (1 - p0))

lemma integral_abs_pow_three_stdBool_eq_stdBoolAbsThirdMoment (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
      =
    stdBoolAbsThirdMoment p0 := by
  simpa [stdBoolAbsThirdMoment] using
    (CubeGaussian.integral_abs_pow_three_stdBool_eq_closed_form (p0 := p0) hp0 hp1)

/-! ### Integrability helpers -/

lemma integrable_abs_pow_three_gaussianReal :
    Integrable (fun z : ℝ => |z| ^ (3 : ℕ)) (ProbabilityTheory.gaussianReal 0 1) := by
  -- Use that the MGF of a Gaussian exists on all of `ℝ`, hence all moments are integrable.
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun z : ℝ => z)
      (ProbabilityTheory.gaussianReal 0 1)) := by
    have : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by
      simp only [interior_univ, Set.mem_univ]
    simp only [integrableExpSet_fun_id_gaussianReal, interior_univ, Set.mem_univ]
  simpa using
    (ProbabilityTheory.integrable_pow_abs_of_mem_interior_integrableExpSet
      (μ := ProbabilityTheory.gaussianReal 0 1) (X := fun z : ℝ => z) h0 3)

lemma integrable_abs_pow_three_stdBool (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) :
    Integrable (fun b : Bool => |stdBool p0 b| ^ (3 : ℕ)) (CubeMeasure.bernoulliBool p0) := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0 hp1
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  -- `Bool` is finite.
  simp

lemma integrable_abs_pow_three_stdBool_on_μCoord (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) :
    Integrable (fun c : Coord => |stdBool p0 c.1| ^ (3 : ℕ)) (μCoord p0) := by
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0 hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  -- `μCoord` is a product; the integrand depends only on the `Bool` component.
  simpa [μCoord] using
    (integrable_abs_pow_three_stdBool (p0 := p0) hp0 hp1).comp_fst
      (ν := ProbabilityTheory.gaussianReal 0 1)

lemma integrable_abs_pow_three_gauss_on_μCoord (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) :
    Integrable (fun c : Coord => |c.2| ^ (3 : ℕ)) (μCoord p0) := by
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0 hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  -- `μCoord` is a product; the integrand depends only on the Gaussian component.
  simpa [μCoord] using
    (integrable_abs_pow_three_gaussianReal).comp_snd (μ := CubeMeasure.bernoulliBool p0)

lemma integral_abs_pow_three_replaceOn_of_not_mem (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (∫ ω : Ω n,
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
        ∂(μ (n := n) p0))
      =
      ∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0) := by
  classical
  -- Reduce to the `k`th coordinate using `integral_comp_eval`.
  let : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have hmeas : Measurable (fun c : Coord => |stdBool p0 c.1| ^ (3 : ℕ)) := by
    classical
    -- `Bool` is finite, so `stdBool` is measurable; then compose with `fst`.
    exact ((measurable_of_finite (stdBool p0)).comp measurable_fst).abs.pow_const 3
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => |stdBool p0 c.1| ^ (3 : ℕ)) (hf := hmeas.aestronglyMeasurable))
  -- On `μCoord`, integrate out the Gaussian component.
  have hμcoord :
      (∫ c : Coord, |stdBool p0 c.1| ^ (3 : ℕ) ∂(μCoord p0)) =
        ∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0) := by
    have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
      CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
    have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
    have hfst :
        (∫ c : Coord, |stdBool p0 c.1| ^ (3 : ℕ) ∂(μCoord p0)) =
          (ProbabilityTheory.gaussianReal 0 1).real Set.univ •
            ∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0) := by
      simpa [μCoord] using
        (MeasureTheory.integral_fun_fst (μ := CubeMeasure.bernoulliBool p0)
          (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun b : Bool => |stdBool p0 b| ^ (3 : ℕ)))
    have hgauss : (ProbabilityTheory.gaussianReal 0 1).real Set.univ = (1 : ℝ) := by
      simp
    simp [hfst, hgauss]
  -- At stage `s` and coordinate `k`, `replaceOn` chooses `X`.
  calc
    (∫ ω : Ω n,
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
        ∂(μ (n := n) p0))
      =
        ∫ ω : Ω n, |stdBool p0 (ω k).1| ^ (3 : ℕ) ∂(μ (n := n) p0) := by
          simp [LindebergTelescope.replaceOn, hk, X]
    _ = ∫ c : Coord, |stdBool p0 c.1| ^ (3 : ℕ) ∂(μCoord p0) := by
          simpa [μ] using h
    _ = _ := hμcoord

lemma integral_abs_pow_three_replaceOn_insert (p0 : ℝ) (_hp0 : 0 < p0) (_hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    (∫ ω : Ω n,
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)
        ∂(μ (n := n) p0))
      =
      ∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1) := by
  classical
  -- On `insert k s`, the `k`th coordinate is Gaussian.
  have hk_mem : k ∈ insert k s := by simp
  have hy_eq :
      (fun ω : Ω n =>
          |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)) =
        fun ω : Ω n => |(ω k).2| ^ (3 : ℕ) := by
    funext ω
    simp [LindebergTelescope.replaceOn, hk_mem, Y]
  -- Reduce to the `k`th coordinate, then integrate out the Bernoulli component.
  let : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) _hp0.le _hp1.le
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0.le _hp1.le
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have hmeas : Measurable (fun c : Coord => |c.2| ^ (3 : ℕ)) := by
    exact (measurable_snd.abs.pow_const 3)
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => |c.2| ^ (3 : ℕ)) (hf := hmeas.aestronglyMeasurable))
  have hμcoord :
      (∫ c : Coord, |c.2| ^ (3 : ℕ) ∂(μCoord p0)) =
        ∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
      CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) _hp0.le _hp1.le
    have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
    have hsnd :
        (∫ c : Coord, |c.2| ^ (3 : ℕ) ∂(μCoord p0)) =
          (CubeMeasure.bernoulliBool p0).real Set.univ •
            ∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1) := by
      simpa [μCoord] using
        (MeasureTheory.integral_fun_snd (μ := CubeMeasure.bernoulliBool p0)
          (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun z : ℝ => |z| ^ (3 : ℕ)))
    -- `simp` sometimes rewrites `Set.univ` on `Bool` into `{false, true}`. Normalize that scalar.
    have huniv : ({false, true} : Set Bool) = Set.univ := by
      ext b; fin_cases b <;> simp
    have hber : (CubeMeasure.bernoulliBool p0).real ({false, true} : Set Bool) = (1 : ℝ) := by
      -- Avoid `simp` loops by rewriting explicitly.
      rw [huniv]
      simpa using (MeasureTheory.probReal_univ (μ := CubeMeasure.bernoulliBool p0))
    have hsnd' :
        (∫ c : Coord, |c.2| ^ (3 : ℕ) ∂(μCoord p0)) =
          (CubeMeasure.bernoulliBool p0).real ({false, true} : Set Bool) *
            ∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1) := by
      simpa [smul_eq_mul] using hsnd
    simpa [hber] using hsnd'
  calc
    (∫ ω : Ω n,
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)
        ∂(μ (n := n) p0))
      = ∫ ω : Ω n, |Y n k ω| ^ (3 : ℕ) ∂(μ (n := n) p0) := by
          simp [Y]
    _ = ∫ ω : Ω n, |(ω k).2| ^ (3 : ℕ) ∂(μ (n := n) p0) := by
          simp [Y]
    _ = ∫ c : Coord, |c.2| ^ (3 : ℕ) ∂(μCoord p0) := by
          simpa [μ] using h
    _ = _ := hμcoord

/-- For `k ∉ s`, the third absolute moments of coordinate `k` before the swap (standardized
Bernoulli) and after it (standard Gaussian) sum to at most `E|stdBool|^3 + 3`. -/
lemma integral_abs_pow_three_replaceOn_add_le (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (∫ ω : Ω n,
        (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
          + |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))
        ∂(μ (n := n) p0))
      ≤
      (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
        + 3 := by
  -- Split the integral and use the one-dimensional bounds.
  have hx :
      (∫ ω : Ω n,
          |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
          ∂(μ (n := n) p0))
        =
        ∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0) :=
    integral_abs_pow_three_replaceOn_of_not_mem (n := n) (p0 := p0) hp0 hp1 s k hk
  have hy :
      (∫ ω : Ω n,
          |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)
          ∂(μ (n := n) p0))
        =
        ∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1) :=
    integral_abs_pow_three_replaceOn_insert (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1
  have hgauss : (∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1)) ≤ 3 :=
    gaussian_third_abs_moment_le_three
  have hsplit :
      (∫ ω : Ω n,
          (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
            + |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))
          ∂(μ (n := n) p0))
        =
        (∫ ω : Ω n,
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
            ∂(μ (n := n) p0))
          +
          (∫ ω : Ω n,
              |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)
              ∂(μ (n := n) p0)) := by
    -- `integral_add` needs integrability. Both summands depend only on one coordinate,
    -- and are integrable since the `Bool` and Gaussian 3rd absolute moments are integrable.
    have : IsProbabilityMeasure (μ (n := n) p0) :=
      μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
    have : IsProbabilityMeasure (μCoord p0) :=
      μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
    have : IsFiniteMeasure (μCoord p0) := by
      infer_instance
    have : ∀ i : Fin n, IsFiniteMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
      dsimp
      infer_instance
    have hInt1 :
        Integrable
          (fun ω : Ω n =>
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
          (μ (n := n) p0) := by
      -- At stage `s`, coordinate `k` is standardized Bernoulli since `k ∉ s`.
      have hIntCoord :
          Integrable (fun c : Coord => |stdBool p0 c.1| ^ (3 : ℕ)) (μCoord p0) :=
        integrable_abs_pow_three_stdBool_on_μCoord (p0 := p0) hp0.le hp1.le
      have hIntEval :
          Integrable (fun ω : Ω n => (fun c : Coord => |stdBool p0 c.1| ^ (3 : ℕ)) (ω k))
            (μ (n := n) p0) := by
        simpa [μ] using
          (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
            (f := fun c : Coord => |stdBool p0 c.1| ^ (3 : ℕ)) hIntCoord)
      simpa [LindebergTelescope.replaceOn, hk, X] using hIntEval
    have hInt2 :
        Integrable
          (fun ω : Ω n =>
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))
          (μ (n := n) p0) := by
      have hIntCoord :
          Integrable (fun c : Coord => |c.2| ^ (3 : ℕ)) (μCoord p0) :=
        integrable_abs_pow_three_gauss_on_μCoord (p0 := p0) hp0.le hp1.le
      have hIntEval :
          Integrable (fun ω : Ω n => (fun c : Coord => |c.2| ^ (3 : ℕ)) (ω k))
            (μ (n := n) p0) := by
        simpa [μ] using
          (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
            (f := fun c : Coord => |c.2| ^ (3 : ℕ)) hIntCoord)
      have hk_mem : k ∈ insert k s := by simp
      simpa [LindebergTelescope.replaceOn, hk_mem, Y] using hIntEval
    simpa using (MeasureTheory.integral_add hInt1 hInt2)
  calc
    (∫ ω : Ω n,
        (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
          + |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))
        ∂(μ (n := n) p0))
        =
        (∫ ω : Ω n,
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
            ∂(μ (n := n) p0))
          +
          (∫ ω : Ω n,
              |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)
              ∂(μ (n := n) p0)) := hsplit
    _ ≤ (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
          + 3 := by
      rw [hx, hy]
      -- Put the Gaussian term on the right and apply its bound.
      have : (∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1)) ≤ 3 := hgauss
      -- `add_le_add_left` gives `gauss + A ≤ 3 + A`; commute the addends.
      have h' :
          (∫ z : ℝ, |z| ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1))
              + (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
            ≤ 3 + (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) :=
        add_le_add_left this _
      simpa [add_comm, add_left_comm, add_assoc] using h'

end CubeGaussian

end

end Invariance.FKMW
