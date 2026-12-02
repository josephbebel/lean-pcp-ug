import Boolean.Polynomial.LindebergSwap
import Invariance.FKMW.CubeGaussian.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.Telescope
import Mathlib.MeasureTheory.Measure.Prod
open Finset

/-!
# The hybrid space for Lindeberg replacement

The probability space for the Lindeberg replacement argument, in the style of
Mossel–O'Donnell–Oleszkiewicz, comparing a multilinear polynomial evaluated at standardized
Bernoulli coordinates with the same polynomial at standard Gaussian coordinates. Each coordinate
carries a pair (Bernoulli bit, Gaussian real) under the product measure, and the hybrid assignment
`Z s` uses the Gaussian on `s` and the standardized Bernoulli elsewhere. The main result,
`singleSwap_bound_poly_on_hybrid`, is the single-coordinate swap bound
`Lindeberg.singleSwap_bound_poly` on this space.

The resulting telescope does not by itself give the error bound of the invariance principle: that
also uses the degree and low-influence hypotheses to control its right-hand side.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace HarmonicMOO
open Boolean

/-! ### Standardized Bernoulli coordinate -/

/-- The standardized {0,1}-Bernoulli(p) random variable: `(B - p) / √(p(1-p))`. -/
def zBool (p : ℝ) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

lemma zBool_true (p : ℝ) :
    zBool p true = (1 - p) / Real.sqrt (p * (1 - p)) := by
  simp [zBool]

lemma zBool_false (p : ℝ) :
    zBool p false = (-p) / Real.sqrt (p * (1 - p)) := by
  simp [zBool]

/-! ### Hybrid probability space and replacement variables -/

variable {n : ℕ} (p : ℝ)

/-- The hybrid sample space: each coordinate is a pair (Bernoulli bit, Gaussian real). -/
abbrev Ω (n : ℕ) : Type := Fin n → Bool × ℝ

/-- The coordinate measure `Bernoulli(p) × N(0,1)`. -/
noncomputable def μCoord (p : ℝ) : Measure (Bool × ℝ) :=
  (CubeMeasure.bernoulliBool p).prod (ProbabilityTheory.gaussianReal 0 1)

/-- The product measure of `n` copies of `μCoord p`. -/
noncomputable def μ (n : ℕ) (p : ℝ) : Measure (Ω n) :=
  Measure.pi (fun _ : Fin n => μCoord p)

/-- The Bernoulli bit at coordinate `i`. -/
def bernCoord (i : Fin n) (ω : Ω n) : Bool := (ω i).1

/-- The Gaussian part at coordinate `i`. -/
def gaussCoord (i : Fin n) (ω : Ω n) : ℝ := (ω i).2

/-- The standardized Bernoulli coordinates `zBool p (bernCoord i)`. -/
def Xbool (n : ℕ) (p : ℝ) : Fin n → Ω n → ℝ :=
  fun i ω => zBool p (bernCoord (n := n) i ω)

/-- The Gaussian coordinates `gaussCoord i` (mean `0`, variance `1`). -/
def Ygauss (n : ℕ) : Fin n → Ω n → ℝ :=
  fun i ω => gaussCoord (n := n) i ω

/-- The hybrid assignment: Gaussian coordinates on `s`, standardized Bernoulli coordinates off `s`. -/
abbrev Z (s : Finset (Fin n)) : Fin n → Ω n → ℝ :=
  LindebergTelescope.replaceOn (n := n) (x := Xbool n p) (y := Ygauss n) s

/-!
The single-coordinate swap bound is applied with base assignment `Z s` and swapped assignment
`Z (insert k s)`, which differ only at coordinate `k`.
-/

section Independence

variable (n)

-- Coordinate functions are iIndepFun under the product measure.
lemma iIndepFun_coord (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.iIndepFun (fun i : Fin n => fun ω : Ω n => ω i) (μ (n := n) p) := by
  classical
  -- Put probability measure structure on each coordinate.
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p) hp0 hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have : IsProbabilityMeasure (μCoord p) := by
    -- Uses `prod.instIsProbabilityMeasure`.
    dsimp [μCoord]
    infer_instance
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p) i) := fun _ =>
    (inferInstance : IsProbabilityMeasure (μCoord p))
  -- Apply the standard `iIndepFun_pi` lemma with `X i = id`.
  have hmeas : ∀ i : Fin n, AEMeasurable (fun x : Bool × ℝ => x) (μCoord p) := by
    intro i
    exact (aemeasurable_id : AEMeasurable (fun x : Bool × ℝ => x) (μCoord p))
  simpa [μ, μCoord] using
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => μCoord p) hmeas)

-- Measurability of the coordinate projections.
lemma measurable_coord (i : Fin n) : Measurable (fun ω : Ω n => ω i) := by
  simpa using (measurable_pi_apply i)

end Independence

/-! ### Single-swap bound on the hybrid space -/

section SingleSwap

variable {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

variable (q : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) (hks : k ∉ s)

/-- The base assignment `Z s` of a swap at coordinate `k` (the argument `_k` is unused). -/
abbrev x0 (p : ℝ) (_k : Fin n) (s : Finset (Fin n)) : Fin n → Ω n → ℝ :=
  Z (n := n) p s

/-- The swapped assignment `Z (insert k s)` of a swap at coordinate `k`. -/
abbrev x1 (p : ℝ) (k : Fin n) (s : Finset (Fin n)) : Fin n → Ω n → ℝ :=
  Z (n := n) p (insert k s)

/-- **Single-swap bound on the hybrid space.** For `ψ` of class `C³` with `|ψ'''| ≤ M`, replacing
coordinate `k` of the hybrid assignment `Z s` by that of `Z (insert k s)` changes
`∫ ψ(q(Z))` by at most `(M/6) ∫ |B|^3 (|Z_k|^3 + |Z'_k|^3)`, where `B = polySplitB q k (Z s)`.
The independence, moment and integrability hypotheses are those of
`Lindeberg.singleSwap_bound_poly`. -/
theorem singleSwap_bound_poly_on_hybrid
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    -- Pointwise agreement off `k`.
    (hxy : ∀ i, i ≠ k → x0 (n := n) p k s i = x1 (n := n) p k s i)
    -- Independence hypotheses.
    (h_indep_x :
      IndepFun (x0 (n := n) p k s k)
        (fun ω =>
          (Lindeberg.polySplitA q k (fun i => x0 (n := n) p k s i ω),
            Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω))) (μ (n := n) p))
    (h_indep_y :
      IndepFun (x1 (n := n) p k s k)
        (fun ω =>
          (Lindeberg.polySplitA q k (fun i => x0 (n := n) p k s i ω),
            Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω))) (μ (n := n) p))
    -- Measurability.
    (hx_meas : ∀ i, AEStronglyMeasurable (x0 (n := n) p k s i) (μ (n := n) p))
    (hy_meas : AEStronglyMeasurable (x1 (n := n) p k s k) (μ (n := n) p))
    -- Moment conditions at coordinate `k`.
    (hx1 : ∫ ω, x0 (n := n) p k s k ω ∂(μ (n := n) p) = 0)
    (hy1 : ∫ ω, x1 (n := n) p k s k ω ∂(μ (n := n) p) = 0)
    (hx2 : ∫ ω, (x0 (n := n) p k s k ω) ^ 2 ∂(μ (n := n) p) = 1)
    (hy2 : ∫ ω, (x1 (n := n) p k s k ω) ^ 2 ∂(μ (n := n) p) = 1)
    -- Integrability hypotheses (exactly as required by `Lindeberg.singleSwap_bound_poly`).
    (h_int_x :
      Integrable (fun ω => ψ (q.eval (fun i => x0 (n := n) p k s i ω))) (μ (n := n) p))
    (h_int_y :
      Integrable (fun ω =>
        ψ (q.eval (fun i => (fun j => if j = k then x1 (n := n) p k s j ω else x0 (n := n) p k s j ω) i)))
        (μ (n := n) p))
    (h_int_rhs :
      Integrable (fun ω =>
        (|Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω)| ^ 3) *
          ((|x0 (n := n) p k s k ω| ^ 3) + (|x1 (n := n) p k s k ω| ^ 3)))
        (μ (n := n) p))
    -- Additional integrability for Taylor polynomial components (as in `singleSwap_bound_poly`).
    (h_int_ψA :
      Integrable (fun ω => ψ (Lindeberg.polySplitA q k (fun i => x0 (n := n) p k s i ω)))
        (μ (n := n) p))
    (h_int_linX :
      Integrable (fun ω => deriv ψ (Lindeberg.polySplitA q k (fun i => x0 (n := n) p k s i ω)) *
        (Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω) * x0 (n := n) p k s k ω)) (μ (n := n) p))
    (h_int_linY :
      Integrable (fun ω => deriv ψ (Lindeberg.polySplitA q k (fun i => x0 (n := n) p k s i ω)) *
        (Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω) * x1 (n := n) p k s k ω)) (μ (n := n) p))
    (h_int_quadX :
      Integrable (fun ω =>
        iteratedDeriv 2 ψ (Lindeberg.polySplitA q k (fun i => x0 (n := n) p k s i ω)) *
          (Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω) ^ 2 * (x0 (n := n) p k s k ω) ^ 2) / 2)
        (μ (n := n) p))
    (h_int_quadY :
      Integrable (fun ω =>
        iteratedDeriv 2 ψ (Lindeberg.polySplitA q k (fun i => x0 (n := n) p k s i ω)) *
          (Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω) ^ 2 * (x1 (n := n) p k s k ω) ^ 2) / 2)
        (μ (n := n) p)) :
    |∫ ω, ψ (q.eval (fun i => (fun j => if j = k then x1 (n := n) p k s j ω else x0 (n := n) p k s j ω) i))
        ∂(μ (n := n) p)
        - ∫ ω, ψ (q.eval (fun i => x0 (n := n) p k s i ω)) ∂(μ (n := n) p)|
      ≤ M / 6 *
          ∫ ω,
            (|Lindeberg.polySplitB q k (fun i => x0 (n := n) p k s i ω)| ^ 3) *
              ((|x0 (n := n) p k s k ω| ^ 3) + (|x1 (n := n) p k s k ω| ^ 3))
            ∂(μ (n := n) p) := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p) hp0 hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by
    infer_instance
  have : IsProbabilityMeasure (μCoord p) := by
    dsimp [μCoord]
    infer_instance
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p) i) := fun _ =>
    (inferInstance : IsProbabilityMeasure (μCoord p))
  have : IsProbabilityMeasure (μ (n := n) p) := by
    dsimp [μ]
    infer_instance
  have hcore :=
    Lindeberg.singleSwap_bound_poly (μ := μ (n := n) p) (p := q) (k := k)
      (x := fun i => x0 (n := n) p k s i) (y := fun i => x1 (n := n) p k s i)
      hxy h_indep_x h_indep_y hx_meas hy_meas hx1 hy1 hx2 hy2
      (ψ := ψ) hψ M hM
      h_int_x h_int_y h_int_rhs
      h_int_ψA h_int_linX h_int_linY h_int_quadX h_int_quadY
  simpa using hcore

end SingleSwap

end HarmonicMOO

end

end Invariance.FKMW
